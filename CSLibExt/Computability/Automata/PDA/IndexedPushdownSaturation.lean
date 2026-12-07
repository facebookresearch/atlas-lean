/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PDA.PushdownSaturation
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Indexed pushdown predecessor saturation

The closure, duplicate-suppression, and operation-count guarantees below assume that Boolean
equality agrees with Lean equality on controls, auxiliary states, and stack symbols
(`LawfulBEq`). Under this assumption, for rules that push at most two symbols, the worklist
processes each discovered edge once. Nonempty rules are indexed by their first transition's
source and label. A binary rule registers a waiter at the intermediate state, meeting any
second edge already processed there. Later second edges meet the registered waiter as they
are processed. Empty rules need no input edge.

The algorithm follows Schwoon, *Model-checking pushdown systems*, 2002, §3.1.3,
Algorithm 1 (Figure 3.3), Lemmas 3.5–3.8 and Theorem 3.4.

## Index operation counts

Let `n` be the number of original automaton states, `d` the number of short rule records,
and `m` the number of input edge records. There are at most `m + n*d` agenda removals:
each pending edge is distinct and each new edge uses a rule's left side and a destination.
`derivedOfferCount_le` bounds all derived offers, including failed duplicate offers.
There are at most `d` pop offers. A nonempty rule is found in its first-leg bucket up to
`n` times, once per first-leg endpoint, so there are at most `n*d` waiter registrations.
A full binary match is keyed by a rule, intermediate state and destination. If the first
edge is processed strictly earlier than the second, the match is visited from the old waiter;
otherwise it is visited from the new waiter and the already processed second edge. In the
equality case the just-inserted outgoing edge is available, so the match still fires once.

Each visit costs a constant number of index operations. The agenda and outgoing buckets
retain at most `m + n*d` edges, the rule indices use `d` records, and a single batch of
offers uses at most `O(n*d)` temporary records. With constant-time state counts and sparse
table operations this gives `O(1 + m + n²*d)` time and `O(1 + m + n*d)` live records.
Computing the original state counts from explicit enumerations can cost an additional `O(n)`.
When the base table is already indexed, duplicate-free and restricted to the rule labels,
there are at most `3*d` relevant labels, each with at most `n²` edges, so the base scan term
is absorbed. The explicit list interface here scans its entire base input. These are index
operation bounds, not a worst-case guarantee for `Std.HashMap` under arbitrary hash functions.

For arbitrary pushes, `DenseNormalForm.normalize` uses one reverse traversal per push word
after counting its length. Its dense numeric stage IDs keep whole words out of hash keys.
If `d'` is the number of emitted short rules, it is the original rule count plus
`∑ (push.length - 2)`, with truncated subtraction. No saturated edge ends at a fresh
control. Thus `arbitraryOfferCount_le` uses `n` rather than the enlarged state
count, with `d'` replacing `d`. A final pass drops edges incident to fresh controls in time
linear in the enlarged edge table. The explicit counting theorems take duplicate-free rule
lists (as in a finite rule set); the executable algorithms also accept duplicate records.
-/

public section

namespace Cslib.Automata.PushdownSaturation.Indexed

open Std

variable {P Q Γ K V E : Type*}

private def get [BEq K] [Hashable K] (b : HashMap K (List V)) (k : K) : List V :=
  b.getD k []

private def add [BEq K] [Hashable K] (b : HashMap K (List V)) (k : K) (v : V) :
    HashMap K (List V) :=
  b.insert k (v :: get b k)

private lemma mem_get_add [BEq K] [Hashable K] [LawfulBEq K]
    {b : HashMap K (List V)} {i j : K} {v w : V} :
    w ∈ get (add b i v) j ↔ (i = j ∧ w = v) ∨ w ∈ get b j := by
  by_cases h : i = j
  · subst j
    simp [get, add, HashMap.getD_insert_self]
  · simp [get, add, HashMap.getD_insert, h]

private lemma nodup_get_add [BEq K] [Hashable K] [LawfulBEq K]
    {b : HashMap K (List V)} {i : K} {v : V} (h : ∀ j, (get b j).Nodup)
    (hv : v ∉ get b i) (j : K) : (get (add b i v) j).Nodup := by
  by_cases he : i = j
  · subst j
    have hh : get (add b i v) i = v :: get b i := HashMap.getD_insert_self
    rw [hh, List.nodup_cons]
    exact ⟨hv, h i⟩
  · have hh : get (add b i v) j = get b j := by
      simp [get, add, HashMap.getD_insert, he]
    rw [hh]
    exact h j

private def key (e : Edge P Q Γ) : Sum P Q × Γ := (e.1, e.2.1)
private def dest (e : Edge P Q Γ) : Sum P Q := e.2.2
private def conclude (r : Rule P Γ) (z : Sum P Q) : Edge P Q Γ := (Sum.inl r.source, r.pop, z)

section Worklist

variable [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]

private structure Plan (P Q Γ : Type*) [BEq P] [BEq Q] [BEq Γ]
    [Hashable (Sum P Q)] [Hashable Γ] where
  pops : List (Edge P Q Γ)
  unary : HashMap (Sum P Q × Γ) (List (Rule P Γ))
  binary : HashMap (Sum P Q × Γ) (List (Rule P Γ × Γ))

private def Plan.addRule (I : Plan P Q Γ) (r : Rule P Γ) : Plan P Q Γ :=
  match r.push with
  | [] => { I with pops := conclude r (Sum.inl r.target) :: I.pops }
  | [a] => { I with unary := add I.unary (Sum.inl r.target, a) r }
  | [a, b] => { I with binary := add I.binary (Sum.inl r.target, a) (r, b) }
  | _ => I

private def compile (rules : List (Rule P Γ)) : Plan P Q Γ :=
  rules.foldr (fun r I ↦ I.addRule r) ⟨[], ∅, ∅⟩

private structure Agenda (E : Type*) [BEq E] [Hashable E] where
  seen : HashSet E
  pending : List E

private def Agenda.offer [BEq E] [Hashable E] (A : Agenda E) (e : E) : Agenda E :=
  if A.seen.contains e then A else ⟨A.seen.insert e, e :: A.pending⟩

private structure Work (P Q Γ : Type*) [BEq P] [BEq Q] [BEq Γ]
    [Hashable (Sum P Q)] [Hashable Γ] where
  agenda : Agenda (Edge P Q Γ)
  out : HashMap (Sum P Q × Γ) (List (Sum P Q))
  wait : HashMap (Sum P Q × Γ) (List (Rule P Γ))

private def offers (I : Plan P Q Γ) (W : Work P Q Γ) (e : Edge P Q Γ)
    (out' : HashMap (Sum P Q × Γ) (List (Sum P Q))) : List (Edge P Q Γ) :=
  (get W.wait (key e)).map (fun r ↦ conclude r (dest e)) ++
    (get I.unary (key e)).map (fun r ↦ conclude r (dest e)) ++
    (get I.binary (key e)).flatMap fun (r, b) ↦
      (get out' (dest e, b)).map (conclude r)

private structure JoinEvent (P Q Γ : Type*) where
  rule : Rule P Γ
  middle : Option (Sum P Q)
  target : Sum P Q
  deriving DecidableEq

private def JoinEvent.edge (j : JoinEvent P Q Γ) : Edge P Q Γ := conclude j.rule j.target

private def joinEvents (I : Plan P Q Γ) (W : Work P Q Γ) (e : Edge P Q Γ)
    (out' : HashMap (Sum P Q × Γ) (List (Sum P Q))) : List (JoinEvent P Q Γ) :=
  (get W.wait (key e)).map (fun r ↦ ⟨r, some e.1, dest e⟩) ++
    (get I.unary (key e)).map (fun r ↦ ⟨r, none, dest e⟩) ++
    (get I.binary (key e)).flatMap fun (r, b) ↦
      (get out' (dest e, b)).map (fun z ↦ ⟨r, some (dest e), z⟩)

private lemma offers_eq_map_events (I : Plan P Q Γ) (W : Work P Q Γ) (e : Edge P Q Γ)
    (out' : HashMap (Sum P Q × Γ) (List (Sum P Q))) :
    offers I W e out' = (joinEvents I W e out').map JoinEvent.edge := by
  simp [offers, joinEvents, List.map_flatMap, List.map_map, Function.comp_def, JoinEvent.edge]

private def register (rs : List (Rule P Γ × Γ)) (u : Sum P Q)
    (wait : HashMap (Sum P Q × Γ) (List (Rule P Γ))) : HashMap (Sum P Q × Γ) (List (Rule P Γ)) :=
  rs.foldr (fun (r, b) w ↦ add w (u, b) r) wait

private def process (I : Plan P Q Γ) (W : Work P Q Γ) (e : Edge P Q Γ)
    (pending : List (Edge P Q Γ)) : Work P Q Γ :=
  let out' := add W.out (key e) (dest e)
  ⟨(offers I W e out').foldl Agenda.offer { W.agenda with pending }, out',
    register (get I.binary (key e)) (dest e) W.wait⟩

private def finish (I : Plan P Q Γ) : Nat → Work P Q Γ → Work P Q Γ
  | 0, W => W
  | n + 1, W =>
    match W.agenda.pending with
    | [] => W
    | e :: pending => finish I n (process I W e pending)

private def initial (I : Plan P Q Γ) (base : List (Edge P Q Γ)) : Work P Q Γ :=
  ⟨(base ++ I.pops).foldl Agenda.offer ⟨∅, []⟩, ∅, ∅⟩

private def runEdges (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) (fuel : Nat) :
    List (Edge P Q Γ) :=
  let I := compile (Q := Q) rules
  (finish I fuel (initial I base)).agenda.seen.toList

/-- Compute the edge closure of an automaton for rules with at most two pushed symbols.
Closure and duplicate suppression require `LawfulBEq` on controls, auxiliary states, and stack
symbols: each Boolean equality test must agree with Lean equality. The executable accepts raw
`BEq` instances but does not guarantee either property without these laws.

Input and output are lists, and output order is unspecified. Rules with longer words are ignored;
use `saturateArbitraryEdges` for a list with arbitrary push lengths. -/
def saturateEdges [Fintype P] [Fintype Q] (rules : List (Rule P Γ))
    (base : List (Edge P Q Γ)) : List (Edge P Q Γ) :=
  runEdges rules base (base.length + (Fintype.card P + Fintype.card Q) * rules.length)

private def countLoop (I : Plan P Q Γ) : Nat → Work P Q Γ → Nat
  | 0, _ => 0
  | n + 1, W =>
    match W.agenda.pending with
    | [] => 0
    | e :: pending =>
      (offers I W e (add W.out (key e) (dest e))).length + countLoop I n (process I W e pending)

/-- Count derived edge offers in the indexed computation, including duplicate conclusions
that the agenda's membership test rejects. Initial base edge insertions are not included. -/
def derivedOfferCount [Fintype P] [Fintype Q] (rules : List (Rule P Γ))
    (base : List (Edge P Q Γ)) : Nat :=
  let I := compile (Q := Q) rules
  let fuel := base.length + (Fintype.card P + Fintype.card Q) * rules.length
  I.pops.length + countLoop I fuel (initial I base)

end Worklist

section IndexLaws

variable [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
variable [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ]

omit [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma compile_pops (rules : List (Rule P Γ)) (e : Edge P Q Γ) :
    e ∈ (compile rules).pops ↔
      ∃ r ∈ rules, r.push = [] ∧ conclude r (Sum.inl r.target) = e := by
  induction rules with
  | nil => simp [compile]
  | cons r rules ih =>
    change e ∈ ((compile rules).addRule r).pops ↔ _
    rcases h : r.push with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
      simp only [Plan.addRule, h, List.mem_cons, ih] <;> grind

private lemma compile_unary (rules : List (Rule P Γ)) (r : Rule P Γ) (s : Sum P Q) (a : Γ) :
    r ∈ get (compile rules).unary (s, a) ↔ r ∈ rules ∧ s = Sum.inl r.target ∧ r.push = [a] := by
  induction rules with
  | nil => simp [compile, get, HashMap.getD_empty]
  | cons t rules ih =>
    change r ∈ get ((compile rules).addRule t).unary (s, a) ↔ _
    rcases h : t.push with _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩ <;>
      simp only [Plan.addRule, h, mem_get_add, ih, List.mem_cons, Prod.mk.injEq] <;> grind

private lemma compile_binary (rules : List (Rule P Γ)) (r : Rule P Γ) (s : Sum P Q) (a b : Γ) :
    (r, b) ∈ get (compile rules).binary (s, a) ↔
      r ∈ rules ∧ s = Sum.inl r.target ∧ r.push = [a, b] := by
  induction rules with
  | nil => simp [compile, get, HashMap.getD_empty]
  | cons t rules ih =>
    change (r, b) ∈ get ((compile rules).addRule t).binary (s, a) ↔ _
    rcases h : t.push with _ | ⟨c, _ | ⟨d, _ | ⟨f, fs⟩⟩⟩ <;>
      simp only [Plan.addRule, h, mem_get_add, ih, List.mem_cons, Prod.mk.injEq] <;> grind

private lemma mem_register (rs : List (Rule P Γ × Γ)) (u : Sum P Q)
    (wait : HashMap (Sum P Q × Γ) (List (Rule P Γ))) (z : Sum P Q) (b : Γ) (r : Rule P Γ) :
    r ∈ get (register rs u wait) (z, b) ↔
      (u = z ∧ (r, b) ∈ rs) ∨ r ∈ get wait (z, b) := by
  induction rs with
  | nil => simp [register]
  | cons a rs ih =>
    rcases a with ⟨t, c⟩
    change r ∈ get (add (register rs u wait) (u, c) t) (z, b) ↔ _
    simp only [mem_get_add, ih, List.mem_cons, Prod.mk.injEq]
    grind

omit [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma pop_count_le (rules : List (Rule P Γ)) : (compile (Q := Q) rules).pops.length ≤
    rules.length := by
  induction rules with
  | nil => simp [compile]
  | cons r rs ih =>
    change ((compile (Q := Q) rs).addRule r).pops.length ≤ (r :: rs).length
    rcases h : r.push with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
      simp only [Plan.addRule, h, List.length_cons] <;> omega

private lemma compile_unary_nodup {rules : List (Rule P Γ)} (h : rules.Nodup)
    (s : Sum P Q) (a : Γ) : (get (compile rules).unary (s, a)).Nodup := by
  induction rules generalizing s a with
  | nil => simp [compile, get, HashMap.getD_empty]
  | cons t rules ih =>
    have h := List.nodup_cons.mp h
    change (get ((compile rules).addRule t).unary (s, a)).Nodup
    rcases he : t.push with _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩
    · simpa only [Plan.addRule, he] using ih h.2 s a
    · simp only [Plan.addRule, he]
      refine nodup_get_add (fun ⟨u, b⟩ ↦ ih h.2 u b) (fun hh ↦ h.1 ?_) _
      exact (compile_unary rules t (Sum.inl t.target) b).mp hh |>.1
    · simpa only [Plan.addRule, he] using ih h.2 s a
    · simpa only [Plan.addRule, he] using ih h.2 s a

private lemma compile_binary_nodup {rules : List (Rule P Γ)} (h : rules.Nodup)
    (s : Sum P Q) (a : Γ) : (get (compile rules).binary (s, a)).Nodup := by
  induction rules generalizing s a with
  | nil => simp [compile, get, HashMap.getD_empty]
  | cons t rules ih =>
    have h := List.nodup_cons.mp h
    change (get ((compile rules).addRule t).binary (s, a)).Nodup
    rcases he : t.push with _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩
    · simpa only [Plan.addRule, he] using ih h.2 s a
    · simpa only [Plan.addRule, he] using ih h.2 s a
    · simp only [Plan.addRule, he]
      refine nodup_get_add (fun ⟨u, b⟩ ↦ ih h.2 u b) (fun hh ↦ h.1 ?_) _
      exact (compile_binary rules t (Sum.inl t.target) b c).mp hh |>.1
    · simpa only [Plan.addRule, he] using ih h.2 s a

private lemma register_nodup {rs : List (Rule P Γ × Γ)} (h : rs.Nodup) (u : Sum P Q)
    (wait : HashMap (Sum P Q × Γ) (List (Rule P Γ)))
    (hw : ∀ k, (get wait k).Nodup) (hf : ∀ (t : Rule P Γ) b, (t, b) ∈ rs → t ∉ get wait (u, b))
    (k : Sum P Q × Γ) : (get (register rs u wait) k).Nodup := by
  induction rs generalizing k with
  | nil => exact hw _
  | cons a rs ih =>
    rcases a with ⟨t, b⟩
    have h := List.nodup_cons.mp h
    change (get (add (register rs u wait) (u, b) t) k).Nodup
    refine nodup_get_add (ih h.2 (fun s c hs ↦ hf s c (List.mem_cons_of_mem _ hs))) ?_ _
    intro he
    rcases (mem_register rs u wait u b t).mp he with he | he
    · exact h.1 he.2
    · exact hf t b (List.mem_cons_self ..) he

end IndexLaws

section AgendaLaws

variable [DecidableEq E] [BEq E] [Hashable E] [LawfulBEq E]

omit [DecidableEq E] in
private lemma Agenda.mem_offer (A : Agenda E) (e f : E) :
    f ∈ (A.offer e).seen ↔ f ∈ A.seen ∨ f = e := by
  by_cases h : e ∈ A.seen
  · have hh := HashSet.mem_iff_contains.mp h
    simp only [Agenda.offer, hh, ite_true]
    exact ⟨Or.inl, fun hf ↦ hf.elim id (fun he ↦ he ▸ h)⟩
  · have hh := HashSet.contains_eq_false_iff_not_mem.mpr h
    simp only [Agenda.offer, hh, Bool.false_eq_true, ite_false, HashSet.mem_insert, beq_iff_eq]
    exact ⟨fun he ↦ he.elim (fun h ↦ Or.inr h.symm) Or.inl,
      fun he ↦ he.elim Or.inr (fun h ↦ Or.inl h.symm)⟩

omit [DecidableEq E] in
private lemma Agenda.mem_fold (A : Agenda E) (es : List E) (f : E) :
    f ∈ (es.foldl Agenda.offer A).seen ↔ f ∈ A.seen ∨ f ∈ es := by
  induction es generalizing A with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, Agenda.mem_offer, List.mem_cons, or_assoc]

private structure Agenda.Valid (A : Agenda E) (done : Finset E) : Prop where
  nodup : A.pending.Nodup
  fresh : ∀ e ∈ A.pending, e ∉ done
  seen_iff : ∀ e, e ∈ A.seen ↔ e ∈ done ∨ e ∈ A.pending

omit [DecidableEq E] in
private lemma Agenda.Valid.offer {A : Agenda E} {done : Finset E} (h : A.Valid done) (e : E) :
    (A.offer e).Valid done := by
  by_cases he : e ∈ A.seen
  · simpa [Agenda.offer, HashSet.mem_iff_contains.mp he] using h
  · have hh := HashSet.contains_eq_false_iff_not_mem.mpr he
    have hd : e ∉ done := fun hh ↦ he ((h.seen_iff e).mpr (Or.inl hh))
    have hp : e ∉ A.pending := fun hh ↦ he ((h.seen_iff e).mpr (Or.inr hh))
    refine ⟨by simp [Agenda.offer, hh, hp, h.nodup], ?_, ?_⟩
    · intro f hf
      simp only [Agenda.offer, hh, Bool.false_eq_true, ite_false, List.mem_cons] at hf
      exact hf.elim (fun he ↦ he ▸ hd) (h.fresh f)
    · intro f
      rw [Agenda.mem_offer, h.seen_iff]
      simp only [Agenda.offer, hh, Bool.false_eq_true, ite_false, List.mem_cons]
      tauto

omit [DecidableEq E] in
private lemma Agenda.Valid.fold {A : Agenda E} {done : Finset E} (h : A.Valid done) (es : List E) :
    (es.foldl Agenda.offer A).Valid done := by
  induction es generalizing A with
  | nil => exact h
  | cons e es ih => exact ih (h.offer e)

omit [LawfulBEq E] in
private lemma Agenda.Valid.pop {A : Agenda E} {done : Finset E} {e : E} {es : List E}
    (h : A.Valid done) (he : A.pending = e :: es) :
    ({A with pending := es} : Agenda E).Valid (insert e done) := by
  have hn := h.nodup
  rw [he, List.nodup_cons] at hn
  refine ⟨hn.2, ?_, ?_⟩
  · intro f hf
    have hh : f ∈ A.pending := by rw [he]; exact List.mem_cons_of_mem e hf
    have hne : f ≠ e := fun heq ↦ hn.1 (heq ▸ hf)
    simp [Finset.mem_insert, hne, h.fresh f hh]
  · intro f
    simpa [he, or_assoc, or_left_comm, or_comm] using h.seen_iff f

end AgendaLaws

section Correctness

private def Premise (D : Finset (Edge P Q Γ)) (r : Rule P Γ) (z : Sum P Q) : Prop :=
  (r.push = [] ∧ z = Sum.inl r.target) ∨
  (∃ a, r.push = [a] ∧ (Sum.inl r.target, a, z) ∈ D) ∨
  ∃ a b u, r.push = [a, b] ∧ (Sum.inl r.target, a, u) ∈ D ∧ (u, b, z) ∈ D

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private def Trigger (D : Finset (Edge P Q Γ)) (e : Edge P Q Γ)
    (r : Rule P Γ) (z : Sum P Q) : Prop :=
  (∃ a, r.push = [a] ∧ (Sum.inl r.target, a, z) = e) ∨
  ∃ a b u, r.push = [a, b] ∧
    (((Sum.inl r.target, a, u) ∈ D ∧ (u, b, z) = e) ∨
      ((Sum.inl r.target, a, u) = e ∧ (u, b, z) ∈ insert e D))

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma premise_insert {D : Finset (Edge P Q Γ)} {e : Edge P Q Γ}
    {r : Rule P Γ} {z : Sum P Q} :
    Premise (insert e D) r z ↔ Premise D r z ∨ Trigger D e r z := by
  simp only [Premise, Trigger, Finset.mem_insert]
  constructor
  · rintro (h | ⟨a, hr, ha | ha⟩ | ⟨a, b, u, hr, h₁ | h₁, h₂⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl ⟨a, hr, ha⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨a, hr, ha⟩))
    · exact Or.inr (Or.inr ⟨a, b, u, hr, Or.inr ⟨h₁, h₂⟩⟩)
    · exact h₂.elim (fun he ↦ Or.inr (Or.inr ⟨a, b, u, hr, Or.inl ⟨h₁, he⟩⟩))
        (fun he ↦ Or.inl (Or.inr (Or.inr ⟨a, b, u, hr, h₁, he⟩)))
  · rintro ((h | ⟨a, h, he⟩ | ⟨a, b, u, h, h₁, h₂⟩) |
      (⟨a, h, he⟩ | ⟨a, b, u, h, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, h, Or.inr he⟩)
    · exact Or.inr (Or.inr ⟨a, b, u, h, Or.inr h₁, Or.inr h₂⟩)
    · exact Or.inr (Or.inl ⟨a, h, Or.inl he⟩)
    · exact Or.inr (Or.inr ⟨a, b, u, h, Or.inr h₁, Or.inl h₂⟩)
    · exact Or.inr (Or.inr ⟨a, b, u, h, Or.inl h₁, h₂⟩)

private lemma eval_edge_cons (D : Finset (Edge P Q Γ)) (F : Finset (Sum P Q))
    (s t : Sum P Q) (a : Γ) (w : List Γ) :
    t ∈ (asNFA D F).evalFrom {s} (a :: w) ↔
      ∃ q, (s, a, q) ∈ D ∧ t ∈ (asNFA D F).evalFrom {q} w := by
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
  simp only [mem_asNFA_step]

private lemma premise_iff_eval (D : Finset (Edge P Q Γ)) (F : Finset (Sum P Q))
    (r : Rule P Γ) (z : Sum P Q) (hr : r.push.length ≤ 2) :
    Premise D r z ↔ z ∈ (asNFA D F).evalFrom {Sum.inl r.target} r.push := by
  rcases h : r.push with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · simp [Premise, h]
  · simp only [eval_edge_cons, NFA.evalFrom_nil, Set.mem_singleton_iff]
    simp [Premise, h]
  · simp only [eval_edge_cons, NFA.evalFrom_nil, Set.mem_singleton_iff]
    simp [Premise, h]
  · simp [h] at hr

private lemma Premise.mono {D D' : Finset (Edge P Q Γ)} {r : Rule P Γ} {z : Sum P Q}
    (h : Premise D r z) (hD : D ⊆ D') : Premise D' r z := by
  rcases h with h | ⟨a, h, ha⟩ | ⟨a, b, u, h, h₁, h₂⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, h, hD ha⟩)
  · exact Or.inr (Or.inr ⟨a, b, u, h, hD h₁, hD h₂⟩)

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]
variable [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
variable [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ]

private structure Valid (rules : List (Rule P Γ)) (W : Work P Q Γ)
    (D : Finset (Edge P Q Γ)) (base closed : Finset (Edge P Q Γ)) : Prop where
  agenda : W.agenda.Valid D
  out : ∀ s a t, t ∈ get W.out (s, a) ↔ (s, a, t) ∈ D
  wait : ∀ r u b, r ∈ get W.wait (u, b) ↔
    ∃ a, r ∈ rules ∧ r.push = [a, b] ∧ (Sum.inl r.target, a, u) ∈ D
  keeps : ∀ e ∈ base, e ∈ W.agenda.seen
  sound : ∀ e ∈ W.agenda.seen, e ∈ closed
  covered : ∀ r ∈ rules, ∀ z, Premise D r z → conclude r z ∈ W.agenda.seen

private lemma out_add {W : Work P Q Γ} {D : Finset (Edge P Q Γ)}
    (h : ∀ s a t, t ∈ get W.out (s, a) ↔ (s, a, t) ∈ D)
    (e : Edge P Q Γ) (s : Sum P Q) (a : Γ) (t : Sum P Q) :
    t ∈ get (add W.out (key e) (dest e)) (s, a) ↔ (s, a, t) ∈ insert e D := by
  rcases e with ⟨u, b, v⟩
  simp only [key, dest, mem_get_add, h, Finset.mem_insert, Prod.mk.injEq]
  grind

private lemma mem_offers {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    (e f : Edge P Q Γ) :
    f ∈ offers (compile rules) W e (add W.out (key e) (dest e)) ↔
      ∃ r ∈ rules, ∃ z, Trigger D e r z ∧ conclude r z = f := by
  rcases e with ⟨s, a, t⟩
  have ho (u : Sum P Q) (b : Γ) (z : Sum P Q) :
      z ∈ get (add W.out (s, a) t) (u, b) ↔ (u, b, z) ∈ insert (s, a, t) D :=
    out_add h.out (s, a, t) u b z
  simp only [offers, key, dest, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists,
    h.wait, compile_unary, compile_binary, ho, Trigger, Prod.mk.injEq, or_assoc]
  constructor
  · rintro (⟨r, ⟨b, hr, hw, hf⟩, he⟩ | ⟨r, ⟨hr, hs, hw⟩, he⟩ |
      ⟨r, b, ⟨hr, hs, hw⟩, z, hz, he⟩)
    · exact ⟨r, hr, t, Or.inr ⟨b, a, s, hw, Or.inl ⟨hf, rfl, rfl, rfl⟩⟩, he⟩
    · exact ⟨r, hr, t, Or.inl ⟨a, hw, hs.symm, rfl, rfl⟩, he⟩
    · exact ⟨r, hr, z, Or.inr ⟨a, b, t, hw, Or.inr ⟨⟨hs.symm, rfl, rfl⟩, hz⟩⟩, he⟩
  · rintro ⟨r, hr, z, ⟨b, hw, hs, rfl, rfl⟩ |
        ⟨b, c, u, hw, ⟨hf, rfl, rfl, rfl⟩ | ⟨⟨hs, rfl, rfl⟩, hz⟩⟩, he⟩
    · exact Or.inr (Or.inl ⟨r, ⟨hr, hs.symm, hw⟩, he⟩)
    · exact Or.inl ⟨r, ⟨b, hr, hw, hf⟩, he⟩
    · exact Or.inr (Or.inr ⟨r, c, ⟨hr, hs.symm, hw⟩, z, hz, he⟩)

private lemma wait_add {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    (e : Edge P Q Γ) (r : Rule P Γ) (u : Sum P Q) (b : Γ) :
    r ∈ get (register (get (compile rules).binary (key e)) (dest e) W.wait) (u, b) ↔
      ∃ a, r ∈ rules ∧ r.push = [a, b] ∧ (Sum.inl r.target, a, u) ∈ insert e D := by
  rcases e with ⟨s, a, t⟩
  simp only [key, dest, mem_register, compile_binary, h.wait, Finset.mem_insert, Prod.mk.injEq]
  grind

private lemma valid_initial {rules : List (Rule P Γ)} {base : List (Edge P Q Γ)}
    {closed : Finset (Edge P Q Γ)} (hb : ∀ e ∈ base, e ∈ closed)
    (hc : ∀ r ∈ rules, ∀ z, Premise closed r z → conclude r z ∈ closed) :
    Valid rules (initial (compile rules) base) ∅ base.toFinset closed := by
  have hv : (⟨∅, []⟩ : Agenda (Edge P Q Γ)).Valid ∅ := ⟨by simp, by simp, by simp⟩
  have hi (e : Edge P Q Γ) : e ∈ (initial (compile rules) base).agenda.seen ↔
      e ∈ base ∨ e ∈ (compile rules).pops := by
    simp [initial, Agenda.mem_fold]
  refine ⟨hv.fold _, by simp [initial, get, HashMap.getD_empty],
    by simp [initial, get, HashMap.getD_empty], ?_, ?_, ?_⟩
  · intro e he
    exact (hi e).mpr (Or.inl (List.mem_toFinset.mp he))
  · intro e he
    rcases (hi e).mp he with hbase | hpop
    · exact hb e hbase
    · obtain ⟨r, hr, hw, rfl⟩ := (compile_pops rules e).mp hpop
      exact hc r hr _ (Or.inl ⟨hw, rfl⟩)
  · intro r hr z hz
    have h : r.push = [] ∧ z = Sum.inl r.target := by simpa [Premise] using hz
    obtain ⟨hw, rfl⟩ := h
    exact (hi _).mpr (Or.inr ((compile_pops rules _).mpr ⟨r, hr, hw, rfl⟩))

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
/-- Under the invariant `Valid rules W D base closed`, a pending edge `e` together with the
processed edges `D` lies in `closed`. -/
private lemma Valid.insert_pending_subset [DecidableEq (Edge P Q Γ)] {rules : List (Rule P Γ)}
    {W : Work P Q Γ} {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    {e : Edge P Q Γ} (he : e ∈ W.agenda.pending) : insert e D ⊆ closed :=
  Finset.insert_subset (h.sound e ((h.agenda.seen_iff e).mpr (Or.inr he)))
    (fun {f} hf ↦ h.sound f ((h.agenda.seen_iff f).mpr (Or.inl hf)))

private lemma valid_process {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    {e : Edge P Q Γ} {pending : List (Edge P Q Γ)} (he : W.agenda.pending = e :: pending)
    (hc : ∀ r ∈ rules, ∀ z, Premise closed r z → conclude r z ∈ closed) :
    Valid rules (process (compile rules) W e pending) (insert e D) base closed := by
  have hs (f : Edge P Q Γ) : f ∈ (process (compile rules) W e pending).agenda.seen ↔
      f ∈ W.agenda.seen ∨ ∃ r ∈ rules, ∃ z, Trigger D e r z ∧ conclude r z = f := by
    simp only [process, Agenda.mem_fold, mem_offers h]
  refine ⟨(h.agenda.pop he).fold _, out_add h.out e, fun r u b ↦ wait_add h e r u b, ?_, ?_, ?_⟩
  · intro f hf
    exact (hs f).mpr (Or.inl (h.keeps f hf))
  · intro f hf
    rcases (hs f).mp hf with hf | ⟨r, hr, z, htr, rfl⟩
    · exact h.sound f hf
    · apply hc r hr z
      exact ((premise_insert).mpr (Or.inr htr)).mono (h.insert_pending_subset (by simp [he]))
  · intro r hr z hz
    apply (hs _).mpr
    exact ((premise_insert).mp hz).elim (fun hz ↦ Or.inl (h.covered r hr z hz))
      (fun hz ↦ Or.inr ⟨r, hr, z, hz, rfl⟩)

private def JoinEvent.Enabled (j : JoinEvent P Q Γ) (D : Finset (Edge P Q Γ)) : Prop :=
  match j.middle with
  | none => ∃ a, j.rule.push = [a] ∧ (Sum.inl j.rule.target, a, j.target) ∈ D
  | some u => ∃ a b, j.rule.push = [a, b] ∧ (Sum.inl j.rule.target, a, u) ∈ D ∧
      (u, b, j.target) ∈ D

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]
  [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma JoinEvent.Enabled.mono {D D' : Finset (Edge P Q Γ)} {j : JoinEvent P Q Γ}
    (h : j.Enabled D) (he : D ⊆ D') : j.Enabled D' := by
  cases hs : j.middle with
  | none =>
    simp only [JoinEvent.Enabled, hs] at h ⊢
    obtain ⟨a, ha, hq⟩ := h
    exact ⟨a, ha, he hq⟩
  | some u =>
    simp only [JoinEvent.Enabled, hs] at h ⊢
    obtain ⟨a, b, hw, hm, hq⟩ := h
    exact ⟨a, b, hw, he hm, he hq⟩

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma fresh_waiter {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    (e : Edge P Q Γ) (he : e ∉ D) {r : Rule P Γ} {b : Γ}
    (hr : (r, b) ∈ get (compile rules).binary (key e)) : r ∉ get W.wait (dest e, b) := by
  rcases e with ⟨s, a, t⟩
  intro hw
  obtain ⟨_, hs, hp⟩ := (compile_binary rules r s a b).mp hr
  obtain ⟨c, _, hq, hf⟩ := (h.wait r t b).mp hw
  have hc : c = a := (List.cons.inj (hq.symm.trans hp)).1
  subst c s
  exact he hf

private lemma join_events_fresh {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    (e : Edge P Q Γ) (he : e ∉ D) {j : JoinEvent P Q Γ}
    (hj : j ∈ joinEvents (compile rules) W e (add W.out (key e) (dest e))) :
    j.rule ∈ rules ∧ j.Enabled (insert e D) ∧ ¬ j.Enabled D := by
  rcases e with ⟨s, a, t⟩
  have ho (u : Sum P Q) (b : Γ) (z : Sum P Q) :
      z ∈ get (add W.out (s, a) t) (u, b) ↔ (u, b, z) ∈ insert (s, a, t) D :=
    out_add h.out (s, a, t) u b z
  simp only [joinEvents, key, dest, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists,
    h.wait, compile_unary, compile_binary, ho, or_assoc] at hj
  rcases hj with ⟨r, ⟨b, hr, hp, hf⟩, rfl⟩ | ⟨r, ⟨hr, hs, hp⟩, rfl⟩ |
    ⟨r, b, ⟨hr, hs, hp⟩, z, hz, rfl⟩
  · refine ⟨hr, ⟨b, a, hp, Finset.mem_insert_of_mem hf, Finset.mem_insert_self _ _⟩, ?_⟩
    rintro ⟨c, d, hq, _, hl⟩
    have hd : d = a := (List.cons.inj (List.cons.inj (hq.symm.trans hp)).2).1
    subst d
    exact he hl
  · subst s
    refine ⟨hr, ⟨a, hp, Finset.mem_insert_self _ _⟩, ?_⟩
    rintro ⟨b, hq, hf⟩
    have hb : b = a := (List.cons.inj (hq.symm.trans hp)).1
    subst b
    exact he hf
  · subst s
    refine ⟨hr, ⟨a, b, hp, Finset.mem_insert_self _ _, hz⟩, ?_⟩
    rintro ⟨c, d, hq, hf, _⟩
    have hc : c = a := (List.cons.inj (hq.symm.trans hp)).1
    subst c
    exact he hf

private structure UniqueBuckets (W : Work P Q Γ) : Prop where
  out : ∀ k, (get W.out k).Nodup
  wait : ∀ k, (get W.wait k).Nodup

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma out_insert_nodup {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (hw : Valid rules W D base closed)
    (hu : UniqueBuckets W) (e : Edge P Q Γ) (he : e ∉ D) (k : Sum P Q × Γ) :
    (get (add W.out (key e) (dest e)) k).Nodup := by
  apply nodup_get_add hu.out
  rcases e with ⟨s, a, t⟩
  exact fun hm ↦ he ((hw.out s a t).mp hm)

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma unique_process {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (hw : Valid rules W D base closed)
    (hr : rules.Nodup) (hu : UniqueBuckets W) (e : Edge P Q Γ) (he : e ∉ D)
    (pending : List (Edge P Q Γ)) : UniqueBuckets (process (compile rules) W e pending) :=
  ⟨out_insert_nodup hw hu e he,
    register_nodup (compile_binary_nodup hr _ _) _ _ hu.wait (fun _ _ ↦ fresh_waiter hw e he)⟩

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma events_nodup {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (hw : Valid rules W D base closed)
    (hr : rules.Nodup) (hu : UniqueBuckets W) (e : Edge P Q Γ) (he : e ∉ D) :
    (joinEvents (compile rules) W e (add W.out (key e) (dest e))).Nodup := by
  rcases e with ⟨s, a, t⟩
  simp only [joinEvents, key, dest, List.nodup_append']
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hu.wait (s, a)).map fun _ _ h ↦ congrArg (fun j : JoinEvent P Q Γ ↦ j.rule) h
  · exact (compile_unary_nodup hr s a).map fun _ _ h ↦
      congrArg (fun j : JoinEvent P Q Γ ↦ j.rule) h
  · intro j h₁ h₂
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨u, _, heq⟩ := List.mem_map.mp h₂
    have hmid := congrArg (fun j : JoinEvent P Q Γ ↦ j.middle) heq
    cases hmid
  · apply List.nodup_flatMap.mpr
    refine ⟨?_, List.Pairwise.imp_of_mem ?_ (compile_binary_nodup hr s a)⟩
    · rintro ⟨r, b⟩ _
      exact (out_insert_nodup hw hu (s, a, t) he (t, b)).map
        (fun _ _ eq ↦ congrArg (fun j : JoinEvent P Q Γ ↦ j.target) eq)
    · intro u v hu hv huv j hj hk
      rcases u with ⟨r, b⟩
      rcases v with ⟨r', b'⟩
      obtain ⟨z, _, hz⟩ := List.mem_map.mp hj
      obtain ⟨z', _, hz'⟩ := List.mem_map.mp hk
      have hrr : r = r' := congrArg (fun j : JoinEvent P Q Γ ↦ j.rule) (hz.trans hz'.symm)
      subst r'
      have hp := (compile_binary rules r s a b).mp hu |>.2.2
      have hp' := (compile_binary rules r s a b').mp hv |>.2.2
      have hb := (List.cons.inj (List.cons.inj (hp.symm.trans hp')).2).1
      exact huv (by subst b'; rfl)
  · intro j hj hk
    obtain ⟨⟨r, b⟩, hrd, hz⟩ := List.mem_flatMap.mp hk
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hj
      have hm : some s = some t := congrArg (fun j : JoinEvent P Q Γ ↦ j.middle) heq
      have hru : u = r := congrArg (fun j : JoinEvent P Q Γ ↦ j.rule) heq
      have hs := Option.some.inj hm
      subst s u
      obtain ⟨c, _, hp, _⟩ := (hw.wait r t a).mp hu
      have hb := (List.cons.inj (List.cons.inj (hp.symm.trans
        ((compile_binary rules r t a b).mp hrd).2.2)).2).1
      subst b
      exact fresh_waiter hw (t, a, t) he hrd hu
    · obtain ⟨u, _, heq⟩ := List.mem_map.mp hj
      have hm := congrArg (fun j : JoinEvent P Q Γ ↦ j.middle) heq
      cases hm

private def eventTrace (I : Plan P Q Γ) : Nat → Work P Q Γ → List (JoinEvent P Q Γ)
  | 0, _ => []
  | n + 1, W =>
    match W.agenda.pending with
    | [] => []
    | e :: pending =>
      joinEvents I W e (add W.out (key e) (dest e)) ++ eventTrace I n (process I W e pending)

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma countLoop_eq (I : Plan P Q Γ) (n : Nat) (W : Work P Q Γ) :
    countLoop I n W = (eventTrace I n W).length := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    cases hp : W.agenda.pending <;>
      simp only [countLoop, eventTrace, hp, List.length_append, offers_eq_map_events,
        List.length_map, List.length_nil, ih]

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma trace_certificate {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    (hr : rules.Nodup) (hu : UniqueBuckets W)
    (hc : ∀ r ∈ rules, ∀ z, Premise closed r z → conclude r z ∈ closed) (n : Nat) :
    (eventTrace (compile rules) n W).Nodup ∧
    ∀ j ∈ eventTrace (compile rules) n W, j.rule ∈ rules ∧ j.Enabled closed ∧ ¬ j.Enabled D := by
  classical
  induction n generalizing W D with
  | zero => simp [eventTrace]
  | succ n ih =>
    cases hp : W.agenda.pending with
    | nil => simp [eventTrace, hp]
    | cons e pending =>
      have he : e ∈ W.agenda.pending := by simp [hp]
      have hn := h.agenda.fresh e he
      have hs : insert e D ⊆ closed := h.insert_pending_subset he
      obtain ⟨hN, hM⟩ := ih (valid_process h hp hc) (unique_process h hr hu e hn pending)
      simp only [eventTrace, hp]
      refine ⟨(events_nodup h hr hu e hn).append hN ?_, ?_⟩
      · intro j hj ht
        exact (hM j ht).2.2 (join_events_fresh h e hn hj).2.1
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨hjr, hjE, hjF⟩ := join_events_fresh h e hn hj
          exact ⟨hjr, hjE.mono hs, hjF⟩
        · obtain ⟨hjr, hjE, hjF⟩ := hM j hj
          exact ⟨hjr, hjE, fun hh ↦ hjF (hh.mono (Finset.subset_insert _ _))⟩

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma valid_finish {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed bound : Finset (Edge P Q Γ)}
    (hc : ∀ r ∈ rules, ∀ z, Premise closed r z → conclude r z ∈ closed)
    (hb : closed ⊆ bound) (n : Nat) (hn : bound.card - D.card ≤ n)
    (h : Valid rules W D base closed) :
    ∃ D', Valid rules (finish (compile rules) n W) D' base closed ∧
      (finish (compile rules) n W).agenda.pending = [] := by
  classical
  induction n generalizing W D with
  | zero =>
    refine ⟨D, h, ?_⟩
    cases he : W.agenda.pending with
    | nil => exact he
    | cons e es =>
      have hp : e ∈ W.agenda.pending := by simp [he]
      have hD : insert e D ⊆ bound := (h.insert_pending_subset hp).trans hb
      have hle := Finset.card_le_card hD
      rw [Finset.card_insert_of_notMem (h.agenda.fresh e hp)] at hle
      omega
  | succ n ih =>
    cases he : W.agenda.pending with
    | nil => exact ⟨D, by simpa only [finish, he] using h, by simp only [finish, he]⟩
    | cons e es =>
      have hp : e ∈ W.agenda.pending := by simp [he]
      have hcard := Finset.card_insert_of_notMem (h.agenda.fresh e hp)
      simpa only [finish, he] using ih (by omega) (valid_process h he hc)

private def visitEnvelope (rules : List (Rule P Γ)) (ends : Finset (Sum P Q)) :
    Finset (JoinEvent P Q Γ) :=
  (rules.toFinset ×ˢ (insert none (ends.image some) ×ˢ ends)).image
    (fun x ↦ ⟨x.1, x.2.1, x.2.2⟩)

omit [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma visitEnvelope_card (rules : List (Rule P Γ)) (ends : Finset (Sum P Q)) :
    (visitEnvelope rules ends).card ≤ rules.length * ((ends.card + 1) * ends.card) := by
  have hn : (none : Option (Sum P Q)) ∉ ends.image some := by simp
  have hs : (ends.image some).card = ends.card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  calc
    _ ≤ (rules.toFinset ×ˢ (insert none (ends.image some) ×ˢ ends)).card := Finset.card_image_le
    _ = rules.toFinset.card * ((ends.card + 1) * ends.card) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_insert_of_notMem hn, hs]
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le rules)

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma countLoop_le {rules : List (Rule P Γ)} {W : Work P Q Γ}
    {D base closed : Finset (Edge P Q Γ)} (h : Valid rules W D base closed)
    (hr : rules.Nodup) (hu : UniqueBuckets W)
    (hc : ∀ r ∈ rules, ∀ z, Premise closed r z → conclude r z ∈ closed)
    (ends : Finset (Sum P Q)) (ht : ∀ e ∈ closed, dest e ∈ ends) (n : Nat) :
    countLoop (compile rules) n W ≤ rules.length * ((ends.card + 1) * ends.card) := by
  classical
  obtain ⟨hN, hJ⟩ := trace_certificate h hr hu hc n
  rw [countLoop_eq, ← List.toFinset_card_of_nodup hN]
  refine (Finset.card_le_card ?_).trans (visitEnvelope_card rules ends)
  intro j hj
  obtain ⟨hrj, hj, _⟩ := hJ j (List.mem_toFinset.mp hj)
  have he : j.middle ∈ insert none (ends.image some) ∧ j.target ∈ ends := by
    cases hm : j.middle with
    | none =>
      simp only [JoinEvent.Enabled, hm] at hj
      obtain ⟨a, _, hq⟩ := hj
      exact ⟨by simp, ht _ hq⟩
    | some u =>
      simp only [JoinEvent.Enabled, hm] at hj
      obtain ⟨a, b, _, h₁, h₂⟩ := hj
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, ht _ h₁, rfl⟩), ht _ h₂⟩
  refine Finset.mem_image.mpr ⟨(j.rule, j.middle, j.target), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hrj, Finset.mem_product.mpr he⟩
  · cases j; rfl

section Finite

variable [Fintype P] [Fintype Q]

private def envelope (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) :
    Finset (Edge P Q Γ) :=
  base.toFinset ∪ (rules.toFinset ×ˢ Finset.univ).image (fun (r, z) ↦ conclude r z)

omit [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma envelope_closes (rules : List (Rule P Γ)) (base : List (Edge P Q Γ))
    (r : Rule P Γ) (hr : r ∈ rules) (z : Sum P Q) : conclude r z ∈ envelope rules base := by
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, z), ?_, rfl⟩)
  simp [hr]

omit [Fintype P] [Fintype Q] [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
/-- The edges of `es` together with the conclusions of `rules` at destinations in `ends`
number at most `es.length + ends.card * rules.length`. -/
private lemma card_conclude_union_le (rules : List (Rule P Γ)) (es : List (Edge P Q Γ))
    (ends : Finset (Sum P Q)) :
    (es.toFinset ∪ (rules.toFinset ×ˢ ends).image (fun (r, z) ↦ conclude r z)).card ≤
      es.length + ends.card * rules.length :=
  calc
    _ ≤ es.toFinset.card + (rules.toFinset ×ˢ ends).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    _ = es.toFinset.card + ends.card * rules.toFinset.card := by
      rw [Finset.card_product, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add (List.toFinset_card_le es)
      (Nat.mul_le_mul_left _ (List.toFinset_card_le rules))

omit [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma envelope_card_le (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) :
    (envelope rules base).card ≤
      base.length + (Fintype.card P + Fintype.card Q) * rules.length :=
  (card_conclude_union_le rules base Finset.univ).trans_eq
    (by rw [Finset.card_univ, Fintype.card_sum])

omit [BEq P] [BEq Q] [BEq Γ] [Hashable (Sum P Q)] [Hashable Γ]
  [LawfulBEq P] [LawfulBEq Q] [LawfulBEq Γ] in
private lemma closure_subset_envelope [Fintype Γ] (rules : List (Rule P Γ))
    (A : StackAutomaton P Q Γ) (base : List (Edge P Q Γ)) (hbase : base.toFinset = A.edges) :
    (saturate rules.toFinset A).edges ⊆ envelope rules base := by
  refine (saturate_isLeast rules.toFinset A).2.2.2 ⟨envelope rules base, A.final⟩ ?_ ?_
  · rw [← hbase]
    exact Finset.subset_union_left
  · intro r hr z _
    exact envelope_closes rules base r (List.mem_toFinset.mp hr) z

private lemma runEdges_toFinset [Fintype Γ] (rules : List (Rule P Γ)) (A : StackAutomaton P Q Γ)
    (base : List (Edge P Q Γ)) (hbase : base.toFinset = A.edges)
    (short : ∀ r ∈ rules, r.push.length ≤ 2) (n : Nat) (bound : Finset (Edge P Q Γ))
    (hBound : (saturate rules.toFinset A).edges ⊆ bound) (hcard : bound.card ≤ n) :
    (runEdges rules base n).toFinset = (saturate rules.toFinset A).edges := by
  let C := saturate rules.toFinset A
  obtain ⟨_, hExt, hClosed, hLeast⟩ := saturate_isLeast rules.toFinset A
  have hc (r : Rule P Γ) (hr : r ∈ rules) (z : Sum P Q) (h : Premise C.edges r z) :
      conclude r z ∈ C.edges :=
    hClosed r (List.mem_toFinset.mpr hr) z ((premise_iff_eval _ _ _ _ (short r hr)).mp h)
  have hb (e : Edge P Q Γ) (he : e ∈ base) : e ∈ C.edges :=
    hExt (hbase ▸ List.mem_toFinset.mpr he)
  let I := compile (Q := Q) rules
  let W := finish I n (initial I base)
  obtain ⟨D, hD, hEmpty⟩ := valid_finish hc hBound n
    (by simpa using hcard) (valid_initial hb hc)
  have hMem (e : Edge P Q Γ) : e ∈ (runEdges rules base n).toFinset ↔ e ∈ D := by
    rw [List.mem_toFinset]
    change e ∈ W.agenda.seen.toList ↔ e ∈ D
    rw [HashSet.mem_toList, hD.agenda.seen_iff, hEmpty]
    simp
  ext e
  rw [hMem]
  refine ⟨fun hd ↦ hD.sound _ ((hD.agenda.seen_iff e).mpr (Or.inl hd)), ?_⟩
  apply hLeast ⟨D, A.final⟩
  · intro f hf
    have hf' := hD.keeps f (hbase.symm ▸ hf)
    simpa [hEmpty] using (hD.agenda.seen_iff f).mp hf'
  · intro r hr z hz
    have hshort := short r (List.mem_toFinset.mp hr)
    have hc' := hD.covered r (List.mem_toFinset.mp hr) z ((premise_iff_eval _ _ _ _ hshort).mpr hz)
    simpa [hEmpty, conclude] using (hD.agenda.seen_iff (conclude r z)).mp hc'

/-- For rules pushing at most two symbols, the indexed worklist and round saturation
return identical edge sets when `base` enumerates exactly `A.edges`. Final states are not part of
the indexed computation. The rule and edge lists may contain duplicate records. -/
lemma saturateEdges_toFinset [Fintype Γ] (rules : List (Rule P Γ)) (A : StackAutomaton P Q Γ)
    (base : List (Edge P Q Γ)) (hbase : base.toFinset = A.edges)
    (short : ∀ r ∈ rules, r.push.length ≤ 2) :
    (saturateEdges rules base).toFinset = (saturate rules.toFinset A).edges :=
  runEdges_toFinset rules A base hbase short _ _ (closure_subset_envelope rules A base hbase)
    (envelope_card_le rules base)

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
/-- Each discovered edge occurs once in the returned list, even with duplicate input records. -/
lemma saturateEdges_nodup (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) :
    (saturateEdges rules base).Nodup := by
  unfold saturateEdges
  exact HashSet.distinct_toList.imp fun h he ↦ by simp [he] at h

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
/-- For rules pushing at most two symbols, the returned list has length at most the input
edge-list length plus the number of rules times the number of automaton states. Each rule can
contribute at most one edge per destination. Operationally the agenda removes each discovered edge
once; the inequality states the bound on the returned list, not a runtime or space theorem. -/
lemma saturateEdges_length_le [Finite Γ] (rules : List (Rule P Γ))
    (base : List (Edge P Q Γ)) (short : ∀ r ∈ rules, r.push.length ≤ 2) :
    (saturateEdges rules base).length ≤
      base.length + (Fintype.card P + Fintype.card Q) * rules.length := by
  classical
  let _ := Fintype.ofFinite Γ
  let A : StackAutomaton P Q Γ := ⟨base.toFinset, ∅⟩
  rw [← List.toFinset_card_of_nodup (saturateEdges_nodup rules base)]
  rw [saturateEdges_toFinset rules A base rfl short]
  exact (Finset.card_le_card (closure_subset_envelope rules A base rfl)).trans
    (envelope_card_le rules base)

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
/-- For a duplicate-free rule list of length `d` and `n` automaton states, the worklist makes
at most `d + d * ((n + 1) * n)` derived edge offers. This counts unsuccessful duplicate
conclusions as well: there are at most `d` initial pops, and each later rule, optional
intermediate state, and destination can trigger an offer at most once. -/
lemma derivedOfferCount_le (rules : List (Rule P Γ)) (base : List (Edge P Q Γ))
    (hr : rules.Nodup) :
    derivedOfferCount rules base ≤ rules.length + rules.length *
      ((Fintype.card P + Fintype.card Q + 1) * (Fintype.card P + Fintype.card Q)) := by
  classical
  let S := envelope rules base
  have hb (e : Edge P Q Γ) (he : e ∈ base) : e ∈ S :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr he)
  have hc (r : Rule P Γ) (h : r ∈ rules) (z : Sum P Q) (_ : Premise S r z) :
      conclude r z ∈ S := envelope_closes rules base r h z
  have hu : UniqueBuckets (initial (compile rules) base) :=
    ⟨by simp [initial, get, HashMap.getD_empty], by simp [initial, get, HashMap.getD_empty]⟩
  unfold derivedOfferCount
  refine Nat.add_le_add (pop_count_le rules) ?_
  simpa only [Finset.card_univ, Fintype.card_sum] using
    countLoop_le (valid_initial hb hc) hr hu hc Finset.univ (fun _ _ ↦ Finset.mem_univ _) _

/-- The indexed edge algorithm, with the input final states retained, recognizes exactly the
reflexive-transitive predecessors of the target configurations. The list `base` enumerates exactly
`A.edges`, with duplicates allowed. Every rule must push at most two symbols, and the original
automaton must have no edge into a control location. -/
lemma saturateEdges_accepts_iff_preStar [Finite Γ] (rules : List (Rule P Γ))
    (A : StackAutomaton P Q Γ) (base : List (Edge P Q Γ)) (hbase : base.toFinset = A.edges)
    (short : ∀ r ∈ rules, r.push.length ≤ 2) (hA : A.NoControlEntry) (x : Configuration P Γ) :
    (⟨(saturateEdges rules base).toFinset, A.final⟩ : StackAutomaton P Q Γ).accepts x ↔
      preStar rules.toFinset A x := by
  let _ := Fintype.ofFinite Γ
  have he := saturateEdges_toFinset rules A base hbase short
  have hf := (saturate_isLeast rules.toFinset A).1
  rw [he, ← hf]
  exact saturate_accepts_iff_preStar rules.toFinset hA x

end Finite

section Arbitrary

open DenseNormalForm (Control freshCount normalize embedEdge embedState oldEdge? liftAutomaton
  TargetsOriginal restrictEdges restrictAutomaton)

variable [Fintype P] [Fintype Q]

private def runNormalized (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) :
    List (Edge (Control P (freshCount rules)) Q Γ) :=
  let rs := normalize rules
  letI : Hashable (Sum (Control P (freshCount rules)) Q) := DenseNormalForm.indexedStateHash
  runEdges rs (base.map embedEdge) (base.length + (Fintype.card P + Fintype.card Q) * rs.length)

/-- Compute the saturated predecessor edges for arbitrary push words. Closure and duplicate
suppression require `LawfulBEq` on controls, auxiliary states, and stack symbols, so Boolean
equality agrees with Lean equality. The executable accepts raw `BEq` instances but does not
guarantee either property without these laws.

Long pushes are split through dense auxiliary controls. The short-rule worklist runs, then
edges incident to auxiliary controls are discarded. With lawful equality, an enlarged saturated
edge can start at a fresh control but cannot end there, so fuel uses the original state count. -/
def saturateArbitraryEdges (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) :
    List (Edge P Q Γ) :=
  (runNormalized rules base).filterMap oldEdge?

private lemma runNormalized_toFinset [Fintype Γ] (rules : List (Rule P Γ))
    (A : StackAutomaton P Q Γ) (base : List (Edge P Q Γ)) (hb : base.toFinset = A.edges) :
    (runNormalized rules base).toFinset =
      (saturate (normalize rules).toFinset (liftAutomaton A)).edges := by
  let rs := normalize rules
  let _ : Hashable (Sum (Control P (freshCount rules)) Q) := DenseNormalForm.indexedStateHash
  let B := liftAutomaton (cap := freshCount rules) A
  let C := saturate rs.toFinset B
  let es := base.map (embedEdge (cap := freshCount rules))
  let ends := (Finset.univ : Finset (Sum P Q)).map (embedState (cap := freshCount rules))
  let bound := es.toFinset ∪ (rs.toFinset ×ˢ ends).image (fun (r, z) ↦ conclude r z)
  have hB : es.toFinset = B.edges := by rw [DenseNormalForm.map_embedEdge_toFinset, hb]; rfl
  have ht : TargetsOriginal C := DenseNormalForm.targets_original_of_least rules A
    (saturate_isLeast rs.toFinset B).2.2.2
  have hsub : C.edges ⊆ bound := by
    intro e he
    rcases Finset.mem_union.mp (closure_subset_envelope rs B es hB he) with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨⟨r, z⟩, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨w, hw⟩ := ht he
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, z), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hr).1,
        Finset.mem_map.mpr ⟨w, Finset.mem_univ _, hw⟩⟩
  have hn : bound.card ≤ base.length + (Fintype.card P + Fintype.card Q) * rs.length :=
    (card_conclude_union_le rs es ends).trans_eq (by simp [es, ends])
  exact runEdges_toFinset rs B es hB (DenseNormalForm.normalize_short rules) _ _ hsub hn

/-- The indexed algorithm for arbitrary finite rules recognizes exactly the original `preStar`
language when its edge result is paired with the original final states. The list `base` enumerates
exactly `A.edges`, with duplicates allowed. The input automaton must not have an edge into a
control location. -/
lemma saturateArbitraryEdges_accepts_iff_preStar [Finite Γ] (rules : List (Rule P Γ))
    (A : StackAutomaton P Q Γ) (base : List (Edge P Q Γ)) (hb : base.toFinset = A.edges)
    (hA : A.NoControlEntry) (x : Configuration P Γ) :
    (⟨(saturateArbitraryEdges rules base).toFinset, A.final⟩ : StackAutomaton P Q Γ).accepts x ↔
      preStar rules.toFinset A x := by
  let _ := Fintype.ofFinite Γ
  let B := liftAutomaton (cap := freshCount rules) A
  let C := saturate (normalize rules).toFinset B
  have he : (saturateArbitraryEdges rules base).toFinset = restrictEdges C.edges := by
    unfold saturateArbitraryEdges
    rw [DenseNormalForm.filterMap_oldEdge_toFinset, runNormalized_toFinset rules A base hb]
  have hf : (restrictAutomaton C).final = A.final :=
    DenseNormalForm.restrict_final_eq_of_lifted (saturate_isLeast (normalize rules).toFinset B).1
  rw [he, ← hf, ← DenseNormalForm.restrictAutomaton_edges C]
  exact DenseNormalForm.restrict_saturate_lift_accepts_iff rules hA x

/-- Count the derived offers made by the short-rule agenda inside the arbitrary-word algorithm.
This starts with the same normalized rule list, lifted edge list and fuel as that algorithm. -/
def arbitraryOfferCount (rules : List (Rule P Γ)) (base : List (Edge P Q Γ)) : Nat :=
  let rs := normalize rules
  letI : Hashable (Sum (Control P (freshCount rules)) Q) := DenseNormalForm.indexedStateHash
  let I := compile (Q := Q) rs
  I.pops.length + countLoop I (base.length + (Fintype.card P + Fintype.card Q) * rs.length)
    (initial I (base.map embedEdge))

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
/-- In dense normalization write `d'` for the number of short emitted rules and `n` for the
number of *original* automaton states. For a duplicate-free original rule list the actual
short-rule agenda makes at most `d' + d' * ((n + 1) * n)` derived offers. Fresh controls
contribute no midpoints or endpoints to the bound. -/
lemma arbitraryOfferCount_le [Finite Γ] (rules : List (Rule P Γ))
    (base : List (Edge P Q Γ)) (hr : rules.Nodup) :
    arbitraryOfferCount rules base ≤ (rules.length + freshCount rules) +
      (rules.length + freshCount rules) *
        ((Fintype.card P + Fintype.card Q + 1) * (Fintype.card P + Fintype.card Q)) := by
  classical
  let _ := Fintype.ofFinite Γ
  let rs := normalize rules
  let _ : Hashable (Sum (Control P (freshCount rules)) Q) := DenseNormalForm.indexedStateHash
  let A : StackAutomaton P Q Γ := ⟨base.toFinset, ∅⟩
  let B := liftAutomaton (cap := freshCount rules) A
  let C := saturate rs.toFinset B
  let es := base.map (embedEdge (cap := freshCount rules))
  let ends := (Finset.univ : Finset (Sum P Q)).map (embedState (cap := freshCount rules))
  obtain ⟨_, hext, hclosed, hleast⟩ := saturate_isLeast rs.toFinset B
  have hB : es.toFinset = B.edges := DenseNormalForm.map_embedEdge_toFinset _
  have hb (e : Edge (Control P (freshCount rules)) Q Γ) (he : e ∈ es) : e ∈ C.edges :=
    hext (hB ▸ List.mem_toFinset.mpr he)
  have hc (r : Rule (Control P (freshCount rules)) Γ) (h : r ∈ rs)
      (z : Sum (Control P (freshCount rules)) Q) (hp : Premise C.edges r z) :
      conclude r z ∈ C.edges :=
    hclosed r (List.mem_toFinset.mpr h) z
      ((premise_iff_eval _ _ _ _ (DenseNormalForm.normalize_short rules r h)).mp hp)
  have ht : TargetsOriginal C := DenseNormalForm.targets_original_of_least rules A hleast
  have hEnd (e : Edge (Control P (freshCount rules)) Q Γ) (he : e ∈ C.edges) :
      dest e ∈ ends := by
    obtain ⟨w, hw⟩ := ht he
    exact Finset.mem_map.mpr ⟨w, Finset.mem_univ _, hw⟩
  have hu : UniqueBuckets (initial (compile rs) es) :=
    ⟨by simp [initial, get, HashMap.getD_empty], by simp [initial, get, HashMap.getD_empty]⟩
  rw [← DenseNormalForm.normalize_length rules]
  unfold arbitraryOfferCount
  refine Nat.add_le_add (pop_count_le rs) ?_
  simpa only [ends, Finset.card_map, Finset.card_univ, Fintype.card_sum] using
    countLoop_le (valid_initial hb hc) (DenseNormalForm.normalize_nodup hr) hu hc ends hEnd _

end Arbitrary
end Correctness

end Cslib.Automata.PushdownSaturation.Indexed
