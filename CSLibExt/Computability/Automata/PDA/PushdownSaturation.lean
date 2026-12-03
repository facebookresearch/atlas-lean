/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

/-!
# Predecessor saturation for pushdown systems

A pushdown rule replaces the first stack symbol by a finite word, leaving the suffix unchanged.
A finite automaton reads the stack from its top and starts in the given control location.
The saturation adds a single edge for a rule whenever its replacement word labels an
existing path from the rule's destination. No automaton states or final states are added.

Sources: A. Bouajjani, J. Esparza and O. Maler, *Reachability analysis of pushdown automata:
application to model-checking*, CONCUR 1997, LNCS 1243; S. Schwoon, *Model-checking pushdown
systems*, 2002, §3.1.1, Lemmas 3.1–3.2 and Theorem 3.2. This file uses a finite round-based
fixed-point computation, not the indexed algorithm in Schwoon's Theorem 3.4.
-/

public section

namespace Cslib.Automata.PushdownSaturation

/-- A pushdown rule pops `pop` at `source`, changes control to `target`, and pushes `push`
with its first symbol becoming the new top. An empty word simply pops the symbol. -/
structure Rule (P Γ : Type*) where
  /-- The control location before the rewrite. -/
  source : P
  /-- The symbol the rule removes from the top. -/
  pop : Γ
  /-- The control location after the rewrite. -/
  target : P
  /-- The word to place before the original stack suffix. -/
  push : List Γ
  deriving DecidableEq

/-- The current control location and the stack, listed top first. -/
abbrev Configuration (P Γ : Type*) := P × List Γ

/-- One step applies a rule at the top of the stack, with the remaining suffix unchanged. -/
inductive Step {P Γ : Type*} (rules : Finset (Rule P Γ)) :
    Configuration P Γ → Configuration P Γ → Prop where
  | rewrite (r : Rule P Γ) (hr : r ∈ rules) (suffix : List Γ) :
      Step rules (r.source, r.pop :: suffix) (r.target, r.push ++ suffix)

/-- A labelled automaton edge between a pair of states, either control or auxiliary states. -/
abbrev Edge (P Q Γ : Type*) := Sum P Q × Γ × Sum P Q

/-- A finite transition table and final-state set. Control locations are `Sum.inl` states and
auxiliary automaton states are `Sum.inr` states. Acceptance of each configuration starts
in its own control location, not in an arbitrary initial state. -/
structure StackAutomaton (P Q Γ : Type*) where
  /-- The finite set of labelled transitions. -/
  edges : Finset (Edge P Q Γ)
  /-- The final states, which may include a control location accepting the empty stack. -/
  final : Finset (Sum P Q)

variable {P Q Γ : Type*}

/-- The ordinary NFA transition semantics of a finite edge table and set of final states.
All and only the control states are initial. -/
def asNFA (edges : Finset (Edge P Q Γ)) (final : Finset (Sum P Q)) : NFA Γ (Sum P Q) where
  step s a := {t | (s, a, t) ∈ edges}
  start := Set.range Sum.inl
  accept := final

@[simp] lemma mem_asNFA_step {edges : Finset (Edge P Q Γ)} {final : Finset (Sum P Q)}
    {s t : Sum P Q} {a : Γ} : t ∈ (asNFA edges final).step s a ↔ (s, a, t) ∈ edges := Iff.rfl

/-- The stack belongs to the NFA language starting at this configuration's own control state. -/
@[expose] def StackAutomaton.accepts (A : StackAutomaton P Q Γ) (x : Configuration P Γ) : Prop :=
  x.2 ∈ (asNFA A.edges A.final).acceptsFrom {Sum.inl x.1}

/-- A stack is accepted exactly when following its symbols from its control location can
reach a final state in the input automaton. -/
lemma StackAutomaton.accepts_iff {A : StackAutomaton P Q Γ} {x : Configuration P Γ} :
    A.accepts x ↔ ∃ q ∈ A.final, q ∈ (asNFA A.edges A.final).evalFrom {Sum.inl x.1} x.2 :=
  NFA.mem_acceptsFrom

/-- No original transition has a control location as its destination. This does not restrict
which locations are final, or which locations are reached by *added* transitions. -/
@[expose] def StackAutomaton.NoControlEntry (A : StackAutomaton P Q Γ) : Prop :=
  ∀ s a p, (s, a, Sum.inl p) ∉ A.edges

/-- A configuration can reach the target language in zero or more stack rewrites. -/
@[expose] def preStar (rules : Finset (Rule P Γ)) (A : StackAutomaton P Q Γ)
    (x : Configuration P Γ) : Prop :=
  ∃ y, Relation.ReflTransGen (Step rules) x y ∧ A.accepts y

/-- The table contains the edge demanded by each rule and every path reading its push word
from the rule's target. This constrains edges only, independently of final states. -/
@[expose] def StackAutomaton.SaturationClosed (A : StackAutomaton P Q Γ)
    (rules : Finset (Rule P Γ)) : Prop :=
  ∀ r ∈ rules, ∀ t ∈ (asNFA A.edges A.final).evalFrom {Sum.inl r.target} r.push,
    (Sum.inl r.source, r.pop, t) ∈ A.edges

private lemma eval_cons {M : NFA Γ (Sum P Q)} {s t : Sum P Q} {a : Γ} {w : List Γ} :
    t ∈ M.evalFrom {s} (a :: w) ↔ ∃ q ∈ M.step s a, t ∈ M.evalFrom {q} w := by
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]

private lemma eval_append {M : NFA Γ (Sum P Q)} {s t : Sum P Q} {u w : List Γ} :
    t ∈ M.evalFrom {s} (u ++ w) ↔ ∃ q ∈ M.evalFrom {s} u, t ∈ M.evalFrom {q} w := by
  rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]

private lemma eval_mono {A B : StackAutomaton P Q Γ} (he : A.edges ⊆ B.edges)
    {s t : Sum P Q} {w : List Γ} (h : t ∈ (asNFA A.edges A.final).evalFrom {s} w) :
    t ∈ (asNFA B.edges B.final).evalFrom {s} w := by
  induction w generalizing s with
  | nil => simpa only [NFA.evalFrom_nil] using h
  | cons a w ih =>
    obtain ⟨q, hq, hrun⟩ := eval_cons.mp h
    exact eval_cons.mpr ⟨q, he hq, ih hrun⟩

section Finite

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]

private def next (edges : Finset (Edge P Q Γ)) (s : Sum P Q) (a : Γ) : Finset (Sum P Q) :=
  (edges.filter fun e ↦ e.1 = s ∧ e.2.1 = a).image fun e ↦ e.2.2

private lemma mem_next {edges : Finset (Edge P Q Γ)} {s t : Sum P Q} {a : Γ} :
    t ∈ next edges s a ↔ (s, a, t) ∈ edges := by
  simp [next, Prod.exists]

/-- The finite set of states reachable from `s` by reading the given word. -/
def endpoints (edges : Finset (Edge P Q Γ)) (s : Sum P Q) : List Γ → Finset (Sum P Q)
  | [] => {s}
  | a :: w => (next edges s a).biUnion fun t ↦ endpoints edges t w

/-- The executable endpoint table agrees with ordinary NFA path semantics. -/
lemma mem_endpoints {edges : Finset (Edge P Q Γ)} {final : Finset (Sum P Q)}
    {s t : Sum P Q} {w : List Γ} :
    t ∈ endpoints edges s w ↔ t ∈ (asNFA edges final).evalFrom {s} w := by
  induction w generalizing s with
  | nil => simp [endpoints]
  | cons a w ih =>
    rw [endpoints, Finset.mem_biUnion, eval_cons]
    simp only [mem_next, ih, asNFA, Set.mem_ofPred_eq]

/-- Acceptance can be tested on the finite set of endpoints of the given stack word. -/
lemma accepts_iff_endpoints (A : StackAutomaton P Q Γ) (x : Configuration P Γ) :
    A.accepts x ↔ ∃ q ∈ endpoints A.edges (Sum.inl x.1) x.2, q ∈ A.final := by
  rw [StackAutomaton.accepts_iff]
  constructor
  · rintro ⟨q, hq, hf⟩
    exact ⟨q, mem_endpoints.mpr hf, hq⟩
  · rintro ⟨q, hf, hq⟩
    exact ⟨q, hq, mem_endpoints.mp hf⟩

/-- The endpoint test supports evaluation of finite acceptance. Use `accepts_iff_endpoints`
for theorem-level access from an importing module. -/
instance (A : StackAutomaton P Q Γ) (x : Configuration P Γ) : Decidable (A.accepts x) :=
  decidable_of_iff _ (accepts_iff_endpoints A x).symm

private def grow (rules : Finset (Rule P Γ)) (edges : Finset (Edge P Q Γ)) :
    Finset (Edge P Q Γ) :=
  edges ∪ rules.biUnion fun r ↦
    (endpoints edges (Sum.inl r.target) r.push).image fun t ↦ (Sum.inl r.source, r.pop, t)

private lemma mem_grow {rules : Finset (Rule P Γ)} {edges : Finset (Edge P Q Γ)}
    {e : Edge P Q Γ} {F : Finset (Sum P Q)} :
    e ∈ grow rules edges ↔ e ∈ edges ∨ ∃ r ∈ rules,
      ∃ q ∈ (asNFA edges F).evalFrom {Sum.inl r.target} r.push,
        (Sum.inl r.source, r.pop, q) = e := by
  simp only [grow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    mem_endpoints (final := F)]

private lemma subset_grow (rules : Finset (Rule P Γ)) (edges : Finset (Edge P Q Γ)) :
    edges ⊆ grow rules edges := Finset.subset_union_left

private lemma grow_subset_of_closed {rules : Finset (Rule P Γ)}
    {A B : StackAutomaton P Q Γ} (he : A.edges ⊆ B.edges) (hc : B.SaturationClosed rules) :
    grow rules A.edges ⊆ B.edges := by
  intro e he'
  rcases (mem_grow (F := A.final)).mp he' with hb | ⟨r, hr, q, hq, rfl⟩
  · exact he hb
  · exact hc r hr q (eval_mono he hq)

private def rounds (rules : Finset (Rule P Γ)) : Nat → Finset (Edge P Q Γ) → Finset (Edge P Q Γ)
  | 0, edges => edges
  | n + 1, edges => if grow rules edges = edges then edges else rounds rules n (grow rules edges)

private lemma subset_rounds (rules : Finset (Rule P Γ)) (n : Nat) (edges : Finset (Edge P Q Γ)) :
    edges ⊆ rounds rules n edges := by
  induction n generalizing edges with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    simp only [rounds]
    split
    · exact Finset.Subset.refl _
    · exact (subset_grow rules edges).trans (ih _)

private lemma grow_rounds_eq [Fintype P] [Fintype Q] [Fintype Γ]
    (rules : Finset (Rule P Γ)) (n : Nat) (edges : Finset (Edge P Q Γ))
    (h : Fintype.card (Edge P Q Γ) - edges.card ≤ n) :
    grow rules (rounds rules n edges) = rounds rules n edges := by
  induction n generalizing edges with
  | zero =>
    have hb := Finset.card_le_univ (grow rules edges)
    have hl : (grow rules edges).card ≤ edges.card := by omega
    exact (Finset.eq_of_subset_of_card_le (subset_grow rules edges) hl).symm
  | succ n ih =>
    by_cases he : grow rules edges = edges
    · simpa only [rounds, ite_eq_left he] using he
    · simp only [rounds, ite_eq_right he]
      have hg : edges.card < (grow rules edges).card :=
        Finset.card_lt_card (lt_of_le_of_ne (subset_grow rules edges) (Ne.symm he))
      apply ih
      omega

/-- Starting from `A`, repeatedly add edges justified by one rule and a path in the current
transition table. Stop at equality or when a fuel counter of size `|P ⊕ Q|² |Γ|` is used up.
The result keeps the same states and final states; the bound suffices to reach a fixed point. -/
def saturate [Fintype P] [Fintype Q] [Fintype Γ]
    (rules : Finset (Rule P Γ)) (A : StackAutomaton P Q Γ) : StackAutomaton P Q Γ :=
  ⟨rounds rules (Fintype.card (Edge P Q Γ)) A.edges, A.final⟩

/-- Round saturation is the least closed extension of the original transition table and
keeps exactly the original final states. No assumption about entering a control is needed for
the least-closure property, as opposed to the characterization by pushdown reachability. -/
lemma saturate_isLeast [Fintype P] [Fintype Q] [Fintype Γ]
    (rules : Finset (Rule P Γ)) (A : StackAutomaton P Q Γ) :
    (saturate rules A).final = A.final ∧ A.edges ⊆ (saturate rules A).edges ∧
      (saturate rules A).SaturationClosed rules ∧
      ∀ B : StackAutomaton P Q Γ, A.edges ⊆ B.edges → B.SaturationClosed rules →
        (saturate rules A).edges ⊆ B.edges := by
  refine ⟨rfl, subset_rounds _ _ _, ?_, ?_⟩
  · intro r hr t ht
    have hfix : grow rules (saturate rules A).edges = (saturate rules A).edges :=
      grow_rounds_eq _ _ _ (Nat.sub_le _ _)
    rw [← hfix]
    exact (mem_grow (F := A.final)).mpr (Or.inr ⟨r, hr, t, ht, rfl⟩)
  · intro B he hc
    suffices ∀ (n : ℕ) (E : Finset (Edge P Q Γ)), E ⊆ B.edges →
        rounds rules n E ⊆ B.edges from this _ _ he
    intro n E hE
    induction n generalizing E with
    | zero => exact hE
    | succ n ih =>
      simp only [rounds]
      split
      · exact hE
      · exact ih _ (grow_subset_of_closed (A := ⟨E, A.final⟩) hE hc)

private def denotation (rules : Finset (Rule P Γ)) (A : StackAutomaton P Q Γ) :
    Sum P Q → List Γ → Prop
  | Sum.inl p, w => preStar rules A (p, w)
  | Sum.inr q, w => w ∈ (asNFA A.edges A.final).acceptsFrom {Sum.inr q}

private def Safe (rules : Finset (Rule P Γ)) (A : StackAutomaton P Q Γ)
    (edges : Finset (Edge P Q Γ)) : Prop :=
  ∀ ⦃s a t⦄, (s, a, t) ∈ edges → ∀ w,
    denotation rules A t w → denotation rules A s (a :: w)

section Semantics

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]

private lemma accepts_cons {M : NFA Γ (Sum P Q)} {s t : Sum P Q} {a : Γ} {w : List Γ}
    (he : t ∈ M.step s a) (hw : w ∈ M.acceptsFrom {t}) : a :: w ∈ M.acceptsFrom {s} := by
  obtain ⟨q, hq, hrun⟩ := NFA.mem_acceptsFrom.mp hw
  exact NFA.mem_acceptsFrom.mpr ⟨q, hq, eval_cons.mpr ⟨t, he, hrun⟩⟩

private lemma safe_original (rules : Finset (Rule P Γ)) {A : StackAutomaton P Q Γ}
    (hA : A.NoControlEntry) : Safe rules A A.edges := by
  intro s a t he w hw
  cases t with
  | inl p => exact (hA s a p he).elim
  | inr q =>
    have hrun : a :: w ∈ (asNFA A.edges A.final).acceptsFrom {s} :=
      accepts_cons he hw
    cases s with
    | inl p => exact ⟨(p, a :: w), Relation.ReflTransGen.refl, hrun⟩
    | inr q => exact hrun

private lemma safe_word {rules : Finset (Rule P Γ)} {A : StackAutomaton P Q Γ}
    {edges : Finset (Edge P Q Γ)} (hE : Safe rules A edges) {s t : Sum P Q} {word : List Γ}
    (hpath : t ∈ (asNFA edges A.final).evalFrom {s} word) (z : List Γ)
    (hz : denotation rules A t z) : denotation rules A s (word ++ z) := by
  induction word generalizing s with
  | nil =>
    have hh : t = s := by simpa using hpath
    simpa [hh] using hz
  | cons a w ih =>
    obtain ⟨q, hq, hw⟩ := eval_cons.mp hpath
    exact hE hq (w ++ z) (ih hw)

end Semantics

private lemma safe_grow {rules : Finset (Rule P Γ)} {A : StackAutomaton P Q Γ}
    {edges : Finset (Edge P Q Γ)} (hE : Safe rules A edges) : Safe rules A (grow rules edges) := by
  intro s a t he w hw
  rcases (mem_grow (F := A.final)).mp he with he | ⟨r, hr, q, hq, hh⟩
  · exact hE he w hw
  · rcases Prod.mk.inj hh with ⟨hs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨ha, ht⟩
    subst s; subst a; subst t
    obtain ⟨x, hx, hacc⟩ := safe_word hE hq w hw
    exact ⟨x, hx.head (Step.rewrite r hr w), hacc⟩

private lemma safe_rounds {rules : Finset (Rule P Γ)} {A : StackAutomaton P Q Γ}
    {edges : Finset (Edge P Q Γ)} (n : Nat) (he : Safe rules A edges) :
    Safe rules A (rounds rules n edges) := by
  induction n generalizing edges with
  | zero => exact he
  | succ n ih =>
    simp only [rounds]
    split
    · exact he
    · exact ih (safe_grow he)

section Acceptance

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]

private lemma accepting_nil (rules : Finset (Rule P Γ)) {A : StackAutomaton P Q Γ}
    {q : Sum P Q} (hq : q ∈ A.final) : denotation rules A q [] := by
  have h : [] ∈ (asNFA A.edges A.final).acceptsFrom {q} := by
    rw [NFA.nil_mem_acceptsFrom]
    exact ⟨q, rfl, hq⟩
  cases q with
  | inl p => exact ⟨(p, []), Relation.ReflTransGen.refl, h⟩
  | inr p => exact h

private lemma accepts_mono {A B : StackAutomaton P Q Γ} (he : A.edges ⊆ B.edges)
    (hf : A.final ⊆ B.final) {x : Configuration P Γ} (hx : A.accepts x) : B.accepts x := by
  obtain ⟨q, hq, hr⟩ := NFA.mem_acceptsFrom.mp hx
  exact NFA.mem_acceptsFrom.mpr ⟨q, hf hq, eval_mono he hr⟩

end Acceptance

private lemma accepts_before_step {rules : Finset (Rule P Γ)} {A : StackAutomaton P Q Γ}
    (hc : grow rules A.edges = A.edges) {x y : Configuration P Γ}
    (h : Step rules x y) (ha : A.accepts y) : A.accepts x := by
  cases h with
  | rewrite r hr suffix =>
    obtain ⟨q, hq, hrun⟩ := NFA.mem_acceptsFrom.mp ha
    obtain ⟨t, ht, hrest⟩ := eval_append.mp hrun
    have he : (Sum.inl r.source, r.pop, t) ∈ A.edges := by
      rw [← hc]
      exact (mem_grow (F := A.final)).mpr (Or.inr ⟨r, hr, t, ht, rfl⟩)
    exact accepts_cons he (NFA.mem_acceptsFrom.mpr ⟨q, hq, hrest⟩)

/-- For finite controls, auxiliary states and stack alphabet, suppose the input stack
    automaton has no edge into a control location. Round saturation terminates at a transition
    table closed under the rule: if the destination reads the pushed word to some state, add
    an edge to that state from the rule's source labelled with its popped symbol. For each
    initial control location and stack, the saturated automaton accepts precisely when some
    configuration accepted by the original automaton is reachable by zero or more rewrites. -/
lemma saturate_accepts_iff_preStar [Fintype P] [Fintype Q] [Fintype Γ]
    (rules : Finset (Rule P Γ)) {A : StackAutomaton P Q Γ} (hA : A.NoControlEntry)
    (x : Configuration P Γ) : (saturate rules A).accepts x ↔ preStar rules A x := by
  let B := saturate rules A
  have hE : A.edges ⊆ B.edges := subset_rounds _ _ _
  have hF : B.final = A.final := rfl
  have hfix : grow rules B.edges = B.edges := grow_rounds_eq _ _ _ (Nat.sub_le _ _)
  change B.accepts x ↔ preStar rules A x
  constructor
  · intro ha
    obtain ⟨q, hq, hrun⟩ := NFA.mem_acceptsFrom.mp ha
    have hsafe : Safe rules A B.edges := safe_rounds _ (safe_original rules hA)
    rw [hF] at hrun hq
    simpa [denotation, Prod.eta] using safe_word hsafe hrun [] (accepting_nil rules hq)
  · rintro ⟨y, hr, ha⟩
    have hB : B.accepts y := accepts_mono hE (hF ▸ Finset.Subset.refl _) ha
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact hB
    | head hstep _ ih => exact accepts_before_step hfix hstep ih

end Finite

namespace DenseNormalForm

/-!
## Dense two-symbol normal form

The reduction is an alternative to Schwoon's Theorem 3.1, which introduces fresh
stack symbols. Here a long rule first writes its last two letters and finishes through
a chain of fresh control locations with bounded numeric IDs, without adding symbols.
-/

variable {P Q Γ : Type*}

/-- One fresh ID for each remaining letter after the initial two-symbol write. -/
def slots (r : Rule P Γ) : Nat := r.push.length - 2

/-- The exact number of distinct fresh stage IDs, counting rule occurrences. -/
def freshCount (rs : List (Rule P Γ)) : Nat :=
  rs.foldl (fun n r ↦ n + slots r) 0

private theorem foldSlots (rs : List (Rule P Γ)) (i : Nat) :
    rs.foldl (fun n r ↦ n + slots r) i = i + freshCount rs := by
  induction rs generalizing i with
  | nil => simp [freshCount]
  | cons r rs ih =>
    change rs.foldl (fun n r ↦ n + slots r) (i + slots r) =
      i + rs.foldl (fun n r ↦ n + slots r) (0 + slots r)
    rw [Nat.zero_add, ih (i + slots r), ih (slots r)]
    omega

@[simp] private theorem freshCount_cons (r : Rule P Γ) (rs : List (Rule P Γ)) :
    freshCount (r :: rs) = slots r + freshCount rs := by
  change rs.foldl (fun n r ↦ n + slots r) (0 + slots r) = _
  rw [Nat.zero_add]
  exact foldSlots rs (slots r)

/-- Each fresh control is a bounded stage ID, disjoint from every original control. -/
abbrev Control (P : Type*) (cap : Nat) := Sum P (Fin cap)
/-- Lists of rules over the original controls and bounded auxiliary IDs. -/
abbrev Rules (P Γ : Type*) (cap : Nat) := List (Rule (Control P cap) Γ)

private def stage {cap : Nat} (q : P) (i : Nat) :
    (w : List Γ) → (i + w.length ≤ cap) → Control P cap
  | [], _ => .inl q
  | _ :: bs, h => .inr ⟨i, by simp only [List.length_cons] at h; omega⟩

private theorem advance {cap i len : Nat} (h : i + (len + 1) ≤ cap) :
    i + 1 + len ≤ cap := by omega

private def continuation {cap : Nat} (q : P) (a b : Γ) (bs : List Γ) (i : Nat)
    (h : i + (b :: bs).length ≤ cap) : Rule (Control P cap) Γ :=
  ⟨stage q i (b :: bs) h, a,
    stage q (i + 1) bs (advance (len := bs.length) (by simpa only [List.length_cons] using h)),
    [b, a]⟩

/-- Emit continuations into a reversed accumulator, with no repeated suffix-length scan. -/
private def tailAcc {cap : Nat} (q : P) :
    (w : List Γ) → Γ → (i : Nat) → (i + w.length ≤ cap) →
      Rules P Γ cap → Rules P Γ cap
  | [], _, _, _, acc => acc
  | b :: bs, a, i, h, acc =>
    tailAcc q bs b (i + 1)
      (advance (len := bs.length) (by simpa only [List.length_cons] using h))
      (continuation q a b bs i h :: acc)

/-- `w` is the reversed original push word. -/
private def emit {cap : Nat} (p : P) (pop : Γ) (q : P) (i : Nat) :
    (w : List Γ) → (i + (w.length - 2) ≤ cap) → Rules P Γ cap → Rules P Γ cap
  | [], _, acc => ⟨.inl p, pop, .inl q, []⟩ :: acc
  | [b], _, acc => ⟨.inl p, pop, .inl q, [b]⟩ :: acc
  | b :: a :: bs, h, acc =>
    have hb : i + bs.length ≤ cap := by simp only [List.length_cons] at h; omega
    tailAcc q bs a i hb (⟨.inl p, pop, stage q i bs hb, [a, b]⟩ :: acc)

private def go {cap : Nat} : (rs : List (Rule P Γ)) → (i : Nat) →
    (i + freshCount rs ≤ cap) → Rules P Γ cap → Rules P Γ cap
  | [], _, _, acc => acc
  | r :: rs, i, h, acc =>
    have hr : i + slots r ≤ cap := by rw [freshCount_cons] at h; omega
    have hs : (i + slots r) + freshCount rs ≤ cap := by
      rw [freshCount_cons] at h; omega
    go rs (i + slots r) hs
      (emit r.source r.pop r.target i r.push.reverse
        (by simpa only [List.length_reverse, slots] using hr) acc)

/-- Compile an arbitrary list without deduplicating, in reverse emission order. -/
def normalize (rs : List (Rule P Γ)) : List (Rule (Control P (freshCount rs)) Γ) :=
  go rs 0 (by simp) []

private theorem tailAcc_length {cap : Nat} (q : P) (w : List Γ) (a : Γ) (i : Nat)
    (h : i + w.length ≤ cap) (acc : Rules P Γ cap) :
    (tailAcc q w a i h acc).length = w.length + acc.length := by
  induction w generalizing a i acc with
  | nil => simp [tailAcc]
  | cons b bs ih =>
    simp only [tailAcc, ih, List.length_cons]
    omega

private theorem emit_length {cap : Nat} (p : P) (pop : Γ) (q : P) (i : Nat) (w : List Γ)
    (h : i + (w.length - 2) ≤ cap) (acc : Rules P Γ cap) :
    (emit p pop q i w h acc).length = 1 + (w.length - 2) + acc.length := by
  rcases w with _ | ⟨b, _ | ⟨a, bs⟩⟩ <;> simp [emit, tailAcc_length] <;> omega

private theorem go_length {cap : Nat} (rs : List (Rule P Γ)) (i : Nat)
    (h : i + freshCount rs ≤ cap) (acc : Rules P Γ cap) :
    (go rs i h acc).length = rs.length + freshCount rs + acc.length := by
  induction rs generalizing i acc with
  | nil => simp [go, freshCount]
  | cons r rs ih =>
    simp only [go, ih, emit_length, List.length_cons, List.length_reverse,
      freshCount_cons, slots]
    omega

theorem normalize_length (rs : List (Rule P Γ)) :
    (normalize rs).length = rs.length + freshCount rs := by
  simpa [normalize] using go_length (cap := freshCount rs) rs 0 (by simp) []

private def Good {cap : Nat} (r : Rule (Control P cap) Γ) : Prop :=
  r.push.length ≤ 2 ∧ (r.push = [] → ∃ p, r.target = .inl p)

private theorem good_cons {cap : Nat} {r : Rule (Control P cap) Γ} {acc : Rules P Γ cap}
    (hr : Good r) (ha : ∀ t ∈ acc, Good t) : ∀ t ∈ r :: acc, Good t := by
  intro t ht
  rcases List.mem_cons.mp ht with he | he
  · subst t; exact hr
  · exact ha t he

private theorem tailAcc_good {cap : Nat} (q : P) (w : List Γ) (a : Γ) (i : Nat)
    (h : i + w.length ≤ cap) (acc : Rules P Γ cap) (ha : ∀ t ∈ acc, Good t) :
    ∀ t ∈ tailAcc q w a i h acc, Good t := by
  induction w generalizing a i acc with
  | nil => exact ha
  | cons b bs ih =>
    rw [tailAcc]
    apply ih
    exact good_cons (by simp [Good, continuation]) ha

private theorem emit_good {cap : Nat} (p : P) (pop : Γ) (q : P) (i : Nat) (w : List Γ)
    (h : i + (w.length - 2) ≤ cap) (acc : Rules P Γ cap) (ha : ∀ t ∈ acc, Good t) :
    ∀ t ∈ emit p pop q i w h acc, Good t := by
  rcases w with _ | ⟨b, _ | ⟨a, bs⟩⟩
  · rw [emit]
    exact good_cons ⟨by simp, fun _ ↦ ⟨q, rfl⟩⟩ ha
  · rw [emit]
    exact good_cons ⟨by simp, by simp⟩ ha
  · rw [emit]
    apply tailAcc_good
    exact good_cons ⟨by simp, by simp⟩ ha

private theorem go_good {cap : Nat} (rs : List (Rule P Γ)) (i : Nat)
    (h : i + freshCount rs ≤ cap) (acc : Rules P Γ cap) (ha : ∀ t ∈ acc, Good t) :
    ∀ t ∈ go rs i h acc, Good t := by
  induction rs generalizing i acc with
  | nil => exact ha
  | cons r rs ih =>
    rw [go]
    apply ih
    exact emit_good _ _ _ _ _ _ _ ha

theorem normalize_short (rs : List (Rule P Γ)) :
    ∀ r ∈ normalize rs, r.push.length ≤ 2 :=
  fun r hr ↦ (go_good (cap := freshCount rs) rs 0 (by simp) [] (by simp) r hr).1

theorem normalize_empty_target (rs : List (Rule P Γ)) :
    ∀ r ∈ normalize rs, r.push = [] → ∃ p, r.target = .inl p :=
  fun r hr ↦ (go_good (cap := freshCount rs) rs 0 (by simp) [] (by simp) r hr).2

/-- Preserve precisely the old control and auxiliary states in the base lists. -/
def embedState {cap : Nat} : Sum P Q ↪ Sum (Control P cap) Q :=
  (⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩ : P ↪ Control P cap).sumMap
    (Function.Embedding.refl Q)

/-- Embed each endpoint of an original edge without changing its symbol. -/
def embedEdge {cap : Nat} : Edge P Q Γ ↪ Edge (Control P cap) Q Γ :=
  embedState.prodMap ((Function.Embedding.refl Γ).prodMap embedState)

/-- Recover the original state, returning none at a fresh stage. -/
def oldState? {cap : Nat} : Sum (Control P cap) Q → Option (Sum P Q)
  | .inl (.inl p) => some (.inl p)
  | .inl (.inr _) => none
  | .inr q => some (.inr q)

/-- Recover an original edge, dropping edges incident to auxiliary controls. -/
def oldEdge? {cap : Nat} (e : Edge (Control P cap) Q Γ) : Option (Edge P Q Γ) :=
  (oldState? e.1).bind fun s ↦ (oldState? e.2.2).map fun t ↦ (s, e.2.1, t)

/-- Use the caller's existing old-state hash; no generic/orphan Sum instance. -/
@[instance_reducible] def indexedStateHash {cap : Nat} [Hashable (Sum P Q)] :
    Hashable (Sum (Control P cap) Q) where
  hash
    | .inl (.inl p) => hash ((0 : Nat), hash (Sum.inl p : Sum P Q))
    | .inr q => hash ((0 : Nat), hash (Sum.inr q : Sum P Q))
    | .inl (.inr j) => hash ((1 : Nat), hash j.val)

/- Specification and proof support, not used by the executable algorithm. -/

private def metaMore (q : P) : List Γ → List (P × List Γ)
  | [] => []
  | b :: bs => (q, b :: bs) :: metaMore q bs

private theorem metaMore_length (q : P) (w : List Γ) :
    (metaMore q w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [metaMore, ih]

private def layout (rs : List (Rule P Γ)) : List (P × List Γ) :=
  match rs with
  | [] => []
  | r :: rs => metaMore r.target (r.push.reverse.drop 2) ++ layout rs

private theorem layout_length (rs : List (Rule P Γ)) :
    (layout rs).length = freshCount rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [layout, List.length_append, metaMore_length, List.length_drop,
      List.length_reverse, ih, freshCount_cons, slots]

private def project (rs : List (Rule P Γ)) :
    Configuration (Control P (freshCount rs)) Γ → Configuration P Γ
  | (.inl p, w) => (p, w)
  | (.inr j, w) =>
    let x := (layout rs)[j.val]'(by rw [layout_length]; exact j.isLt)
    (x.1, x.2.reverse ++ w)

private theorem index_eq_of_drop_cons {α : Type*} (xs : List α) (i : Nat)
    {x : α} {rest : List α} (h : xs.drop i = x :: rest) (hi : i < xs.length) :
    xs[i] = x := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      have h' : b :: bs = x :: rest := by simpa using h
      exact (List.cons.inj h').1
    | succ i =>
      have h' : bs.drop i = x :: rest := by simpa using h
      have hi' : i < bs.length := by simp only [List.length_cons] at hi; omega
      exact ih i h' hi'

private theorem stage_projects (rs : List (Rule P Γ)) (q : P) (w z : List Γ) (i : Nat)
    (h : i + w.length ≤ freshCount rs) (rest : List (P × List Γ))
    (hg : (layout rs).drop i = metaMore q w ++ rest) :
    project rs (stage q i w h, z) = (q, w.reverse ++ z) := by
  cases w with
  | nil => rfl
  | cons b bs =>
    have hd : (layout rs).drop i = (q, b :: bs) :: (metaMore q bs ++ rest) := by
      simpa [metaMore] using hg
    have hi : i < (layout rs).length := by
      rw [layout_length]
      simp only [List.length_cons] at h
      omega
    have hp := index_eq_of_drop_cons (layout rs) i hd hi
    simp [stage, project, hp]

/- Membership is preserved as the reversed accumulator is extended, so a
   block can use the final emitted table without reconstructing its list. -/

private theorem tailAcc_subset {cap : Nat} (q : P) (w : List Γ) (a : Γ) (i : Nat)
    (h : i + w.length ≤ cap) (acc : Rules P Γ cap) {r : Rule (Control P cap) Γ}
    (hr : r ∈ acc) : r ∈ tailAcc q w a i h acc := by
  induction w generalizing a i acc with
  | nil => exact hr
  | cons b bs ih =>
    rw [tailAcc]
    apply ih
    exact List.mem_cons_of_mem _ hr

private theorem emit_subset {cap : Nat} (p : P) (pop : Γ) (q : P) (i : Nat)
    (w : List Γ) (h : i + (w.length - 2) ≤ cap) (acc : Rules P Γ cap)
    {r : Rule (Control P cap) Γ} (hr : r ∈ acc) : r ∈ emit p pop q i w h acc := by
  rcases w with _ | ⟨b, _ | ⟨a, bs⟩⟩
  · rw [emit]; exact List.mem_cons_of_mem _ hr
  · rw [emit]; exact List.mem_cons_of_mem _ hr
  · rw [emit]; apply tailAcc_subset; exact List.mem_cons_of_mem _ hr

private theorem go_subset {cap : Nat} (rs : List (Rule P Γ)) (i : Nat)
    (h : i + freshCount rs ≤ cap) (acc : Rules P Γ cap)
    {r : Rule (Control P cap) Γ} (hr : r ∈ acc) : r ∈ go rs i h acc := by
  induction rs generalizing i acc with
  | nil => exact hr
  | cons t ts ih =>
    rw [go]
    exact ih _ _ _ (emit_subset _ _ _ _ _ _ _ hr)

private theorem tailAcc_reaches {cap : Nat} (S : Finset (Rule (Control P cap) Γ))
    (q : P) (w : List Γ) (a : Γ) (i : Nat) (h : i + w.length ≤ cap)
    (acc : Rules P Γ cap) (cover : ∀ r ∈ tailAcc q w a i h acc, r ∈ S) (z : List Γ) :
    Relation.ReflTransGen (Step S) (stage q i w h, a :: z)
      (.inl q, w.reverse ++ a :: z) := by
  induction w generalizing a i acc z with
  | nil => exact .refl
  | cons b bs ih =>
    have hn : i + 1 + bs.length ≤ cap :=
      advance (len := bs.length) (by simpa only [List.length_cons] using h)
    let k := continuation q a b bs i h
    have hc : ∀ r ∈ tailAcc q bs b (i + 1) hn (k :: acc), r ∈ S := by
      intro r hr
      apply cover
      simpa only [tailAcc, k] using hr
    have hk : k ∈ S := hc _ (tailAcc_subset q bs b (i + 1) hn _ (by simp))
    have hpath := ih b (i + 1) hn (k :: acc) hc (a :: z)
    have hstep : Step S (stage q i (b :: bs) h, a :: z)
        (stage q (i + 1) bs hn, b :: a :: z) := Step.rewrite k hk z
    simpa [List.reverse_cons, List.append_assoc] using hpath.head hstep

private theorem emit_reaches {cap : Nat} (S : Finset (Rule (Control P cap) Γ))
    (p : P) (pop : Γ) (q : P) (i : Nat) (w : List Γ) (h : i + (w.length - 2) ≤ cap)
    (acc : Rules P Γ cap) (cover : ∀ r ∈ emit p pop q i w h acc, r ∈ S) (z : List Γ) :
    Relation.ReflTransGen (Step S) (.inl p, pop :: z) (.inl q, w.reverse ++ z) := by
  rcases w with _ | ⟨b, _ | ⟨a, bs⟩⟩
  · let k : Rule (Control P cap) Γ := ⟨.inl p, pop, .inl q, []⟩
    exact .single (Step.rewrite k (cover k (by simp [emit, k])) z)
  · let k : Rule (Control P cap) Γ := ⟨.inl p, pop, .inl q, [b]⟩
    exact .single (Step.rewrite k (cover k (by simp [emit, k])) z)
  · have hb : i + bs.length ≤ cap := by simp only [List.length_cons] at h; omega
    let k : Rule (Control P cap) Γ := ⟨.inl p, pop, stage q i bs hb, [a, b]⟩
    have hc : ∀ r ∈ tailAcc q bs a i hb (k :: acc), r ∈ S := by
      intro r hr
      apply cover
      simpa only [emit, k] using hr
    have hk : k ∈ S := hc _ (tailAcc_subset q bs a i hb _ (by simp))
    have hpath := tailAcc_reaches S q bs a i hb (k :: acc) hc (b :: z)
    have hstep : Step S (.inl p, pop :: z) (stage q i bs hb, a :: b :: z) :=
      Step.rewrite k hk z
    simpa [List.reverse_cons, List.append_assoc] using hpath.head hstep

private theorem go_reaches {cap : Nat} (S : Finset (Rule (Control P cap) Γ))
    (rs : List (Rule P Γ)) (i : Nat) (h : i + freshCount rs ≤ cap) (acc : Rules P Γ cap)
    (cover : ∀ k ∈ go rs i h acc, k ∈ S) (r : Rule P Γ) (hr : r ∈ rs) (z : List Γ) :
    Relation.ReflTransGen (Step S) (.inl r.source, r.pop :: z) (.inl r.target, r.push ++ z) := by
  induction rs generalizing i acc with
  | nil => simp at hr
  | cons t ts ih =>
    have ht : i + slots t ≤ cap := by rw [freshCount_cons] at h; omega
    have hn : i + slots t + freshCount ts ≤ cap := by rw [freshCount_cons] at h; omega
    have hw : i + (t.push.reverse.length - 2) ≤ cap := by
      simpa only [List.length_reverse, slots] using ht
    let acc' := emit t.source t.pop t.target i t.push.reverse hw acc
    have hc : ∀ k ∈ go ts (i + slots t) hn acc', k ∈ S := by
      intro k hk
      apply cover
      simpa only [go, acc'] using hk
    rcases List.mem_cons.mp hr with he | hr
    · subst r
      have hemit : ∀ k ∈ acc', k ∈ S := by
        intro k hk
        exact hc k (go_subset ts (i + slots t) hn acc' hk)
      simpa only [List.reverse_reverse] using
        emit_reaches S t.source t.pop t.target i t.push.reverse hw acc hemit z
    · exact ih (i + slots t) hn acc' hc hr

private theorem drop_cons_next {α : Type*} (xs : List α) (i : Nat)
    {x : α} {rest : List α} (h : xs.drop i = x :: rest) : xs.drop (i + 1) = rest := by
  have he := congrArg (List.drop 1) h
  simpa [List.drop_drop, Nat.add_comm] using he

private theorem drop_prefix {α : Type*} (pre post : List α) :
    (pre ++ post).drop pre.length = post := by
  induction pre with
  | nil => rfl
  | cons a as ih => exact ih

private theorem all_cons {α : Type*} {f : α → Prop} {x : α} {xs : List α}
    (h : f x) (hs : ∀ y ∈ xs, f y) : ∀ y ∈ x :: xs, f y := by
  intro y hy
  rcases List.mem_cons.mp hy with he | hey
  · subst y; exact h
  · exact hs y hey

section Reflection

variable [DecidableEq P] [DecidableEq Γ]

private def Projects (rs : List (Rule P Γ)) (r : Rule (Control P (freshCount rs)) Γ) : Prop :=
  ∀ z, Relation.ReflTransGen (Step rs.toFinset)
    (project rs (r.source, r.pop :: z)) (project rs (r.target, r.push ++ z))

private theorem continuation_projects (rs : List (Rule P Γ)) (q : P) (a b : Γ) (bs : List Γ)
    (i : Nat) (h : i + (b :: bs).length ≤ freshCount rs) (rest : List (P × List Γ))
    (hg : (layout rs).drop i = metaMore q (b :: bs) ++ rest) :
    Projects rs (continuation q a b bs i h) := by
  have hn : i + 1 + bs.length ≤ freshCount rs :=
    advance (len := bs.length) (by simpa only [List.length_cons] using h)
  have ht : (layout rs).drop (i + 1) = metaMore q bs ++ rest :=
    drop_cons_next _ _ (by simpa [metaMore] using hg)
  intro z
  change Relation.ReflTransGen (Step rs.toFinset)
    (project rs (stage q i (b :: bs) h, a :: z))
    (project rs (stage q (i + 1) bs hn, b :: a :: z))
  rw [stage_projects rs q (b :: bs) _ i h rest hg,
    stage_projects rs q bs _ (i + 1) hn rest ht]
  simpa [List.reverse_cons, List.append_assoc] using
    (Relation.ReflTransGen.refl : Relation.ReflTransGen (Step rs.toFinset)
      (q, bs.reverse ++ b :: a :: z) (q, bs.reverse ++ b :: a :: z))

private theorem tailAcc_projects (rs : List (Rule P Γ)) (q : P) (w : List Γ) (a : Γ)
    (i : Nat) (h : i + w.length ≤ freshCount rs) (acc : Rules P Γ (freshCount rs))
    (rest : List (P × List Γ)) (hg : (layout rs).drop i = metaMore q w ++ rest)
    (ha : ∀ k ∈ acc, Projects rs k) : ∀ k ∈ tailAcc q w a i h acc, Projects rs k := by
  induction w generalizing a i acc with
  | nil => exact ha
  | cons b bs ih =>
    rw [tailAcc]
    apply ih
    · exact drop_cons_next _ _ (by simpa [metaMore] using hg)
    · exact all_cons (continuation_projects rs q a b bs i h rest hg) ha

private theorem emit_projects (rs : List (Rule P Γ)) (r : Rule P Γ) (hr : r ∈ rs)
    (i : Nat) (w : List Γ) (hw : w.reverse = r.push)
    (h : i + (w.length - 2) ≤ freshCount rs) (acc : Rules P Γ (freshCount rs))
    (rest : List (P × List Γ)) (hg : (layout rs).drop i = metaMore r.target (w.drop 2) ++ rest)
    (ha : ∀ k ∈ acc, Projects rs k) :
    ∀ k ∈ emit r.source r.pop r.target i w h acc, Projects rs k := by
  have hR : r ∈ rs.toFinset := List.mem_toFinset.mpr hr
  rcases w with _ | ⟨b, _ | ⟨a, bs⟩⟩
  · rw [emit]
    refine all_cons ?_ ha
    intro z
    change Relation.ReflTransGen (Step rs.toFinset) (r.source, r.pop :: z) (r.target, z)
    simpa [← hw] using Relation.ReflTransGen.single (Step.rewrite r hR z)
  · rw [emit]
    refine all_cons ?_ ha
    intro z
    change Relation.ReflTransGen (Step rs.toFinset) (r.source, r.pop :: z) (r.target, b :: z)
    simpa [← hw] using Relation.ReflTransGen.single (Step.rewrite r hR z)
  · have hb : i + bs.length ≤ freshCount rs := by simp only [List.length_cons] at h; omega
    have hbs : (layout rs).drop i = metaMore r.target bs ++ rest := hg
    rw [emit]
    refine tailAcc_projects rs r.target bs a i hb _ rest hbs (all_cons ?_ ha)
    intro z
    change Relation.ReflTransGen (Step rs.toFinset) (r.source, r.pop :: z)
      (project rs (stage r.target i bs hb, a :: b :: z))
    rw [stage_projects rs r.target bs _ i hb rest hbs]
    simpa [← hw, List.reverse_cons, List.append_assoc] using
      Relation.ReflTransGen.single (Step.rewrite r hR z)

private theorem go_projects (rs todo : List (Rule P Γ)) (i : Nat)
    (h : i + freshCount todo ≤ freshCount rs) (acc : Rules P Γ (freshCount rs))
    (hg : (layout rs).drop i = layout todo) (hr : ∀ r ∈ todo, r ∈ rs)
    (ha : ∀ k ∈ acc, Projects rs k) : ∀ k ∈ go todo i h acc, Projects rs k := by
  induction todo generalizing i acc with
  | nil => exact ha
  | cons r todo ih =>
    let pre := metaMore r.target (r.push.reverse.drop 2)
    have hpre : pre.length = slots r := by
      simp only [pre, metaMore_length, List.length_drop, List.length_reverse, slots]
    have hg' : (layout rs).drop (i + slots r) = layout todo := calc
      _ = ((layout rs).drop i).drop (slots r) := by simp [List.drop_drop]
      _ = _ := by
        rw [hg]
        change (pre ++ layout todo).drop (slots r) = layout todo
        rw [← hpre]
        exact drop_prefix _ _
    rw [go]
    apply ih
    · exact hg'
    · intro t ht
      exact hr t (List.mem_cons_of_mem _ ht)
    · exact emit_projects rs r (hr r (by simp)) i r.push.reverse (List.reverse_reverse _) _ _
        (layout todo) hg ha

private def liftConfig {cap : Nat} (x : Configuration P Γ) : Configuration (Control P cap) Γ :=
  (.inl x.1, x.2)

private theorem step_project (rs : List (Rule P Γ))
    {x y : Configuration (Control P (freshCount rs)) Γ}
    (h : Step (normalize rs).toFinset x y) :
    Relation.ReflTransGen (Step rs.toFinset) (project rs x) (project rs y) := by
  cases h with
  | rewrite r hr z =>
    exact go_projects rs rs 0 (by simp) [] (by simp) (fun _ h ↦ h) (by simp)
      r (List.mem_toFinset.mp hr) z

private theorem step_lift (rs : List (Rule P Γ)) {x y : Configuration P Γ}
    (h : Step rs.toFinset x y) : Relation.ReflTransGen (Step (normalize rs).toFinset)
      (liftConfig x) (liftConfig y) := by
  cases h with
  | rewrite r hr z =>
    exact go_reaches (normalize rs).toFinset rs 0 (by simp) []
      (fun k hk ↦ List.mem_toFinset.mpr hk) r (List.mem_toFinset.mp hr) z

/-- Dense normalization preserves and reflects reachability between embedded old configurations. -/
theorem normalize_reaches_iff (rs : List (Rule P Γ)) (x y : Configuration P Γ) :
    Relation.ReflTransGen (Step (normalize rs).toFinset)
        (Sum.inl x.1, x.2) (Sum.inl y.1, y.2) ↔
      Relation.ReflTransGen (Step rs.toFinset) x y := by
  change Relation.ReflTransGen (Step (normalize rs).toFinset) (liftConfig x) (liftConfig y) ↔
    Relation.ReflTransGen (Step rs.toFinset) x y
  constructor
  · intro h
    have he := h.lift' (project rs) (fun _ _ hs ↦ step_project rs hs)
    simpa [Function.onFun, liftConfig, project, Prod.eta] using he
  · intro h
    exact h.lift' liftConfig (fun _ _ hs ↦ step_lift rs hs)

end Reflection

section Nodup

/-- For a continuation its source ID suffices for disjointness; for a long starter use
its target ID. An old-to-old starter retains the entire original rule as its key. -/
private def emissionKey {cap : Nat} (r : Rule (Control P cap) Γ) :
    Rule P Γ ⊕ (Nat ⊕ Nat) :=
  match r.source, r.target with
  | .inr j, _ => .inr (.inl j.val)
  | .inl _, .inr j => .inr (.inr j.val)
  | .inl p, .inl q => .inl ⟨p, r.pop, q, r.push⟩

private def KeyAllowed (src dst : Nat) (todo : List (Rule P Γ)) :
    Rule P Γ ⊕ (Nat ⊕ Nat) → Prop
  | .inl r => r ∉ todo
  | .inr (.inl j) => j < src
  | .inr (.inr j) => j < dst

private def AccOk {cap : Nat} (src dst : Nat) (todo : List (Rule P Γ))
    (acc : Rules P Γ cap) : Prop :=
  acc.Nodup ∧ ∀ r ∈ acc, KeyAllowed src dst todo (emissionKey r)

private lemma keyAllowed_mono {src dst src' dst' : Nat} {todo todo' : List (Rule P Γ)}
    (hs : src ≤ src') (ht : dst ≤ dst') (hl : ∀ r ∈ todo', r ∈ todo)
    (k : Rule P Γ ⊕ (Nat ⊕ Nat)) (hk : KeyAllowed src dst todo k) :
    KeyAllowed src' dst' todo' k := by
  rcases k with r | (j | j)
  · exact fun hr ↦ hk (hl r hr)
  · exact Nat.lt_of_lt_of_le hk hs
  · exact Nat.lt_of_lt_of_le hk ht

private lemma accOk_cons {cap src dst src' dst' : Nat} {todo todo' : List (Rule P Γ)}
    {acc : Rules P Γ cap} {r : Rule (Control P cap) Γ} (ha : AccOk src dst todo acc)
    (hs : src ≤ src') (ht : dst ≤ dst') (hl : ∀ r ∈ todo', r ∈ todo)
    (hn : ¬ KeyAllowed src dst todo (emissionKey r))
    (hb : KeyAllowed src' dst' todo' (emissionKey r)) : AccOk src' dst' todo' (r :: acc) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hr ↦ hn (ha.2 _ hr), ha.1⟩, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with he | he
  · subst e; exact hb
  · exact keyAllowed_mono hs ht hl _ (ha.2 _ he)

private lemma tailAcc_accOk {cap : Nat} (q : P) (w : List Γ) (a : Γ) (i : Nat)
    (h : i + w.length ≤ cap) (acc : Rules P Γ cap) (dst : Nat) (todo : List (Rule P Γ))
    (ha : AccOk i dst todo acc) : AccOk (i + w.length) dst todo (tailAcc q w a i h acc) := by
  induction w generalizing a i acc with
  | nil => exact ha
  | cons b bs ih =>
    have he : i + 1 + bs.length = i + (b :: bs).length := by
      simp only [List.length_cons]; omega
    rw [← he, tailAcc]
    apply ih
    refine accOk_cons ha (by omega) (Nat.le_refl _) (fun _ h ↦ h) ?_ ?_
    · change ¬ i < i
      exact Nat.lt_irrefl i
    · change i < i + 1
      exact Nat.lt_succ_self i

private lemma prepend_short {cap : Nat} (r : Rule P Γ) (i : Nat) (todo : List (Rule P Γ))
    (acc : Rules P Γ cap) (ha : AccOk i i (r :: todo) acc) (hr : r ∉ todo) :
    AccOk i i todo (⟨.inl r.source, r.pop, .inl r.target, r.push⟩ :: acc) := by
  have he : (⟨r.source, r.pop, r.target, r.push⟩ : Rule P Γ) = r := by cases r; rfl
  refine accOk_cons ha (Nat.le_refl _) (Nat.le_refl _) (fun _ ↦ List.mem_cons_of_mem r) ?_ ?_
  · simp [emissionKey, KeyAllowed, he]
  · simpa [emissionKey, KeyAllowed, he] using hr

private lemma emit_accOk {cap : Nat} (p : P) (pop : Γ) (q : P) (i : Nat) (w : List Γ)
    (h : i + (w.length - 2) ≤ cap) (acc : Rules P Γ cap) (todo : List (Rule P Γ))
    (ha : AccOk i i (⟨p, pop, q, w.reverse⟩ :: todo) acc)
    (hr : (⟨p, pop, q, w.reverse⟩ : Rule P Γ) ∉ todo) :
    AccOk (i + (w.length - 2)) (i + (w.length - 2)) todo (emit p pop q i w h acc) := by
  rcases w with _ | ⟨b, _ | ⟨a, _ | ⟨c, cs⟩⟩⟩
  · exact prepend_short ⟨p, pop, q, []⟩ i todo acc ha hr
  · exact prepend_short ⟨p, pop, q, [b]⟩ i todo acc ha hr
  · exact prepend_short ⟨p, pop, q, [a, b]⟩ i todo acc ha hr
  · have hb : i + (c :: cs).length ≤ cap := h
    let k : Rule (Control P cap) Γ := ⟨.inl p, pop, stage q i (c :: cs) hb, [a, b]⟩
    have hk : AccOk i (i + (c :: cs).length) todo (k :: acc) := by
      refine accOk_cons ha (Nat.le_refl _) (Nat.le_add_right _ _)
        (fun _ ↦ List.mem_cons_of_mem _) ?_ ?_
      · change ¬ i < i
        exact Nat.lt_irrefl i
      · change i < i + (c :: cs).length
        simp only [List.length_cons]
        omega
    exact tailAcc_accOk q (c :: cs) a i hb (k :: acc) (i + (c :: cs).length) todo hk

private lemma go_nodup {cap : Nat} (rs : List (Rule P Γ)) (i : Nat) (h : i + freshCount rs ≤ cap)
    (acc : Rules P Γ cap) (hr : rs.Nodup) (ha : AccOk i i rs acc) : (go rs i h acc).Nodup := by
  induction rs generalizing i acc with
  | nil => exact ha.1
  | cons r rs ih =>
    have hnod := List.nodup_cons.mp hr
    have hb : i + (r.push.reverse.length - 2) ≤ cap := by
      rw [List.length_reverse]
      rw [freshCount_cons] at h
      simp only [slots] at h
      omega
    have he : (⟨r.source, r.pop, r.target, r.push.reverse.reverse⟩ : Rule P Γ) = r := by
      rw [List.reverse_reverse]
    have hh := emit_accOk r.source r.pop r.target i r.push.reverse hb acc rs
      (by simpa only [he] using ha) (by simpa only [he] using hnod.1)
    rw [go]
    apply ih
    · exact hnod.2
    · simpa only [slots, List.length_reverse] using hh

/-- Duplicate-free original rule occurrences emit duplicate-free normalized records. -/
theorem normalize_nodup {rs : List (Rule P Γ)} (hr : rs.Nodup) : (normalize rs).Nodup :=
  go_nodup rs 0 (by simp) [] hr ⟨by simp, by simp⟩

end Nodup

section Automaton

/-- Lift the transitions and finals with no edges or finals at fresh controls. -/
@[expose] def liftAutomaton {cap : Nat} (A : StackAutomaton P Q Γ) :
    StackAutomaton (Control P cap) Q Γ :=
  ⟨A.edges.map embedEdge, A.final.map embedState⟩

/-- Every automaton edge ends at an embedded old state. -/
@[expose] def TargetsOriginal {cap : Nat} (A : StackAutomaton (Control P cap) Q Γ) : Prop :=
  ∀ ⦃s a t⦄, (s, a, t) ∈ A.edges → t ∈ Set.range embedState

lemma lift_targets_original {cap : Nat} (A : StackAutomaton P Q Γ) :
    TargetsOriginal (liftAutomaton (cap := cap) A) := by
  intro s a t he
  change (s, a, t) ∈ A.edges.map embedEdge at he
  obtain ⟨⟨u, b, v⟩, _, hv⟩ := Finset.mem_map.mp he
  exact ⟨v, congrArg (fun e ↦ e.2.2) hv⟩

/-- Lifting preserves the no-control-entry hypothesis, including at fresh controls. -/
lemma lift_noControlEntry {cap : Nat} {A : StackAutomaton P Q Γ} (hA : A.NoControlEntry) :
    (liftAutomaton (cap := cap) A).NoControlEntry := by
  intro s a p he
  change (s, a, Sum.inl p) ∈ A.edges.map embedEdge at he
  obtain ⟨⟨u, b, v⟩, hv, heq⟩ := Finset.mem_map.mp he
  have hdest : embedState v = Sum.inl p := congrArg (fun e ↦ e.2.2) heq
  cases v with
  | inl q => exact hA u b q hv
  | inr q =>
    change Sum.inr q = Sum.inl p at hdest
    cases hdest

private lemma bridge_eval_cons {σ : Type*} {M : NFA Γ σ} {s t : σ} {a : Γ} {w : List Γ} :
    t ∈ M.evalFrom {s} (a :: w) ↔ ∃ q ∈ M.step s a, t ∈ M.evalFrom {q} w := by
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]

private lemma evalFrom_original_iff {cap : Nat}
    {A : StackAutomaton P Q Γ} {B : StackAutomaton (Control P cap) Q Γ}
    (hE : ∀ s a t, embedEdge (s, a, t) ∈ B.edges ↔ (s, a, t) ∈ A.edges)
    (hT : TargetsOriginal B) (s : Sum P Q) (v : Sum (Control P cap) Q) (w : List Γ) :
    v ∈ (asNFA B.edges B.final).evalFrom {embedState s} w ↔
      ∃ t ∈ (asNFA A.edges A.final).evalFrom {s} w, embedState t = v := by
  induction w generalizing s with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_left]
    exact eq_comm
  | cons a w ih =>
    rw [bridge_eval_cons]
    constructor
    · rintro ⟨u, hu, hw⟩
      obtain ⟨q, rfl⟩ := hT (mem_asNFA_step.mp hu)
      obtain ⟨t, ht, he⟩ := (ih q).mp hw
      exact ⟨t, bridge_eval_cons.mpr
        ⟨q, mem_asNFA_step.mpr ((hE s a q).mp (mem_asNFA_step.mp hu)), ht⟩, he⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨q, hq, hw⟩ := bridge_eval_cons.mp ht
      exact ⟨embedState q, mem_asNFA_step.mpr ((hE s a q).mpr (mem_asNFA_step.mp hq)),
        (ih q).mpr ⟨t, hw, rfl⟩⟩

private lemma accepts_original_iff {cap : Nat}
    {A : StackAutomaton P Q Γ} {B : StackAutomaton (Control P cap) Q Γ}
    (hE : ∀ s a t, embedEdge (s, a, t) ∈ B.edges ↔ (s, a, t) ∈ A.edges)
    (hT : TargetsOriginal B) (hF : ∀ s, embedState s ∈ B.final ↔ s ∈ A.final)
    (x : Configuration P Γ) : B.accepts (Sum.inl x.1, x.2) ↔ A.accepts x := by
  rw [StackAutomaton.accepts_iff, StackAutomaton.accepts_iff]
  constructor
  · rintro ⟨t, ht, hw⟩
    obtain ⟨q, hq, rfl⟩ := (evalFrom_original_iff hE hT (Sum.inl x.1) t x.2).mp hw
    exact ⟨q, (hF q).mp ht, hq⟩
  · rintro ⟨q, hq, hw⟩
    exact ⟨embedState q, (hF q).mpr hq,
      (evalFrom_original_iff hE hT (Sum.inl x.1) (embedState q) x.2).mpr ⟨q, hw, rfl⟩⟩

/-- Lifting preserves acceptance at each embedded original control. -/
lemma lift_accepts_iff {cap : Nat} (A : StackAutomaton P Q Γ) (x : Configuration P Γ) :
    (liftAutomaton (cap := cap) A).accepts (Sum.inl x.1, x.2) ↔ A.accepts x := by
  exact accepts_original_iff (A := A) (B := liftAutomaton A)
    (fun s a t ↦ Finset.mem_map' embedEdge (a := (s, a, t))) (lift_targets_original A)
    (fun s ↦ Finset.mem_map' embedState (a := s)) x

/-- No configuration at a fresh control is accepted by the lifted input. -/
lemma lift_accepts_original {cap : Nat} (A : StackAutomaton P Q Γ)
    {x : Configuration (Control P cap) Γ} (hx : (liftAutomaton A).accepts x) :
    ∃ y : Configuration P Γ, (Sum.inl y.1, y.2) = x ∧ A.accepts y := by
  rcases x with ⟨p, w⟩
  have hs : (Sum.inl p : Sum (Control P cap) Q) ∈ Set.range embedState := by
    obtain ⟨f, hf, hw⟩ := StackAutomaton.accepts_iff.mp hx
    cases w with
    | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hw
      subst f
      change Sum.inl p ∈ A.final.map embedState at hf
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hf
      exact ⟨u, hu⟩
    | cons a w =>
      obtain ⟨t, ht, _⟩ := bridge_eval_cons.mp hw
      rw [mem_asNFA_step] at ht
      change (Sum.inl p, a, t) ∈ A.edges.map embedEdge at ht
      obtain ⟨⟨u, b, v⟩, _, he⟩ := Finset.mem_map.mp ht
      exact ⟨u, congrArg Prod.fst he⟩
  obtain ⟨s, hs⟩ := hs
  cases s with
  | inl q =>
    change Sum.inl (Sum.inl q : Control P cap) = Sum.inl p at hs
    have he := Sum.inl.inj hs
    subst p
    exact ⟨(q, w), rfl, (lift_accepts_iff A (q, w)).mp hx⟩
  | inr q =>
    change Sum.inr q = Sum.inl p at hs
    cases hs

@[simp] lemma embedState_inl {cap : Nat} (p : P) :
    embedState (Q := Q) (cap := cap) (.inl p) = .inl (.inl p) := by rw [embedState]; rfl

@[simp] lemma embedState_inr {cap : Nat} (q : Q) :
    embedState (P := P) (cap := cap) (.inr q) = .inr q := by rw [embedState]; rfl

lemma oldState?_eq_some {cap : Nat} (t : Sum (Control P cap) Q) (s : Sum P Q) :
    oldState? t = some s ↔ t = embedState s := by
  cases t with
  | inl c => cases c <;> cases s <;> simp [oldState?]
  | inr q => cases s <;> simp [oldState?]

lemma oldEdge?_eq_some {cap : Nat} (e : Edge (Control P cap) Q Γ) (d : Edge P Q Γ) :
    oldEdge? e = some d ↔ e = embedEdge d := by
  rcases e with ⟨u, a, v⟩
  rcases d with ⟨s, b, t⟩
  change ((oldState? u).bind fun y ↦ (oldState? v).map fun z ↦ (y, a, z)) = some (s, b, t) ↔
    (u, a, v) = (embedState s, b, embedState t)
  cases hu : oldState? u <;> cases hv : oldState? v <;>
    simp [hu, hv, ← oldState?_eq_some]

private def pullbackTable {α β : Type*} (s : Finset β) (e : α ↪ β) (f : β → Option α)
    (hf : ∀ b a, f b = some a ↔ b = e a) : Finset α :=
  s.filterMap f fun b c a hb hc ↦ ((hf b a).mp hb).trans ((hf c a).mp hc).symm

private lemma mem_pullbackTable {α β : Type*} {s : Finset β} {e : α ↪ β}
    {f : β → Option α} {hf : ∀ b a, f b = some a ↔ b = e a} {a : α} :
    a ∈ pullbackTable s e f hf ↔ e a ∈ s := by
  simp only [pullbackTable, Finset.mem_filterMap, hf, exists_eq_right]

/-- Drop edges incident to fresh controls in one pass. -/
def restrictEdges {cap : Nat} (es : Finset (Edge (Control P cap) Q Γ)) : Finset (Edge P Q Γ) :=
  pullbackTable es embedEdge oldEdge? oldEdge?_eq_some

@[simp] lemma mem_restrictEdges {cap : Nat} {es : Finset (Edge (Control P cap) Q Γ)}
    {e : Edge P Q Γ} : e ∈ restrictEdges es ↔ embedEdge e ∈ es :=
  mem_pullbackTable

/-- Drop edges and finals incident to fresh controls in one pass over each table. -/
def restrictAutomaton {cap : Nat} (B : StackAutomaton (Control P cap) Q Γ) :
    StackAutomaton P Q Γ :=
  ⟨restrictEdges B.edges, pullbackTable B.final embedState oldState? oldState?_eq_some⟩

/-- Restricting the automaton and restricting its outgoing table give the same edges. -/
lemma restrictAutomaton_edges {cap : Nat} (B : StackAutomaton (Control P cap) Q Γ) :
    (restrictAutomaton B).edges = restrictEdges B.edges := by rw [restrictAutomaton]

@[simp] lemma mem_restrictFinal {cap : Nat} {B : StackAutomaton (Control P cap) Q Γ}
    {s : Sum P Q} : s ∈ (restrictAutomaton B).final ↔ embedState s ∈ B.final :=
  mem_pullbackTable (hf := oldState?_eq_some)

/-- When the enlarged finals are lifted originals, restriction recovers the original finals. -/
lemma restrict_final_eq_of_lifted {cap : Nat} {A : StackAutomaton P Q Γ}
    {B : StackAutomaton (Control P cap) Q Γ} (h : B.final = A.final.map embedState) :
    (restrictAutomaton B).final = A.final := by
  ext s
  rw [mem_restrictFinal, h, Finset.mem_map']

/-- Without incoming edges at fresh controls, restriction preserves every original language. -/
lemma restrict_accepts_iff {cap : Nat} (B : StackAutomaton (Control P cap) Q Γ)
    (hT : TargetsOriginal B) (x : Configuration P Γ) :
    (restrictAutomaton B).accepts x ↔ B.accepts (Sum.inl x.1, x.2) := by
  refine (accepts_original_iff (A := restrictAutomaton B) (B := B) ?_ hT ?_ x).symm
  · intro s a t
    exact mem_restrictEdges.symm
  · intro s
    exact mem_restrictFinal.symm

section ListCompatibility

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]

lemma map_embedEdge_toFinset {cap : Nat} (es : List (Edge P Q Γ)) :
    (es.map (embedEdge (cap := cap))).toFinset = es.toFinset.map embedEdge := by
  ext e
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]

lemma filterMap_oldEdge_toFinset {cap : Nat} (es : List (Edge (Control P cap) Q Γ)) :
    (es.filterMap oldEdge?).toFinset = restrictEdges es.toFinset := by
  ext e
  simp only [List.mem_toFinset, List.mem_filterMap, oldEdge?_eq_some, mem_restrictEdges,
    exists_eq_right]

end ListCompatibility

private lemma eval_ends_original {cap : Nat} {A : StackAutomaton (Control P cap) Q Γ}
    (hA : TargetsOriginal A) {s t : Sum (Control P cap) Q} {w : List Γ}
    (hs : w = [] → s ∈ Set.range embedState)
    (ht : t ∈ (asNFA A.edges A.final).evalFrom {s} w) : t ∈ Set.range embedState := by
  induction w generalizing s with
  | nil =>
    rw [NFA.evalFrom_nil, Set.mem_singleton_iff] at ht
    exact ht.symm ▸ hs rfl
  | cons a w ih =>
    obtain ⟨u, hu, hw⟩ := bridge_eval_cons.mp ht
    exact ih (s := u) (fun _ ↦ hA (mem_asNFA_step.mp hu)) hw

section SaturationBridge

variable [DecidableEq P] [DecidableEq Γ]

/-- Dense normalization and lifting preserve the original predecessor language. -/
lemma preStar_lift_iff (rs : List (Rule P Γ)) (A : StackAutomaton P Q Γ) (x : Configuration P Γ) :
    preStar (normalize rs).toFinset (liftAutomaton A) (Sum.inl x.1, x.2) ↔
      preStar rs.toFinset A x := by
  constructor
  · rintro ⟨y, hr, hy⟩
    obtain ⟨z, he, hz⟩ := lift_accepts_original A hy
    subst y
    exact ⟨z, (normalize_reaches_iff rs x z).mp hr, hz⟩
  · rintro ⟨y, hr, hy⟩
    exact ⟨(Sum.inl y.1, y.2), (normalize_reaches_iff rs x y).mpr hr,
      (lift_accepts_iff A y).mpr hy⟩

/-- A least closure of the lifted input cannot add an edge targeting a fresh control.
The witness table is proof-only; its added edges use only emitted rules and old endpoints. -/
lemma targets_original_of_least [Finite P] [Finite Q] (rs : List (Rule P Γ))
    (A : StackAutomaton P Q Γ) {B : StackAutomaton (Control P (freshCount rs)) Q Γ}
    (hleast : ∀ C : StackAutomaton (Control P (freshCount rs)) Q Γ,
      (liftAutomaton A).edges ⊆ C.edges → C.SaturationClosed (normalize rs).toFinset →
      B.edges ⊆ C.edges) : TargetsOriginal B := by
  classical
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite Q
  let old : Finset (Sum P Q) := Finset.univ
  let R := (normalize rs).toFinset
  let offer (r : Rule (Control P (freshCount rs)) Γ) (t : Sum P Q) :
      Edge (Control P (freshCount rs)) Q Γ := (Sum.inl r.source, r.pop, embedState t)
  let C : StackAutomaton (Control P (freshCount rs)) Q Γ :=
    ⟨(liftAutomaton A).edges ∪ R.biUnion (fun r ↦ old.image (offer r)), B.final⟩
  have hT : TargetsOriginal C := by
    intro s a t ht
    change (s, a, t) ∈ (liftAutomaton A).edges ∪ R.biUnion (fun r ↦ old.image (offer r)) at ht
    rcases Finset.mem_union.mp ht with hb | hn
    · exact lift_targets_original A hb
    · obtain ⟨r, _, he⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨z, _, h⟩ := Finset.mem_image.mp he
      exact ⟨z, congrArg (fun e : Edge (Control P (freshCount rs)) Q Γ ↦ e.2.2) h⟩
  have hC : C.SaturationClosed (normalize rs).toFinset := by
    intro r hr t ht
    have hstart (hw : r.push = []) :
        (Sum.inl r.target : Sum (Control P (freshCount rs)) Q) ∈ Set.range embedState := by
      obtain ⟨p, hp⟩ := normalize_empty_target rs r (List.mem_toFinset.mp hr) hw
      exact ⟨Sum.inl p, congrArg Sum.inl hp.symm⟩
    obtain ⟨z, hz⟩ := eval_ends_original hT hstart ht
    change (Sum.inl r.source, r.pop, t) ∈ _ ∪ R.biUnion (fun r ↦ old.image (offer r))
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨r, hr,
      Finset.mem_image.mpr ⟨z, Finset.mem_univ _, by rw [← hz]⟩⟩
  intro s a t he
  exact hT (hleast C Finset.subset_union_left hC he)

/-- Dense normalization, round saturation, and restriction recognize the original predecessors. -/
lemma restrict_saturate_lift_accepts_iff [Fintype P] [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (rs : List (Rule P Γ)) {A : StackAutomaton P Q Γ} (hA : A.NoControlEntry)
    (x : Configuration P Γ) :
    (restrictAutomaton (saturate (normalize rs).toFinset (liftAutomaton A))).accepts x ↔
      preStar rs.toFinset A x := by
  have hleast := (saturate_isLeast (normalize rs).toFinset (liftAutomaton A)).2.2.2
  exact (restrict_accepts_iff _ (targets_original_of_least rs A hleast) x).trans
    ((saturate_accepts_iff_preStar (normalize rs).toFinset (lift_noControlEntry hA)
      (Sum.inl x.1, x.2)).trans (preStar_lift_iff rs A x))

end SaturationBridge
end Automaton

end DenseNormalForm

end Cslib.Automata.PushdownSaturation
