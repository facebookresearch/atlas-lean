/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import Mathlib.Algebra.BigOperators.Fin
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A certificate check for k-Flow Weight Assignment

This file defines a certificate for the k-Flow Weight Assignment problem `kfwaDec` and a Boolean
check on decoded data, and proves that an instance is a yes-instance exactly when some certificate
of polynomially bounded length passes the check.

A certificate lists, for each arc, a rank for its tail and a rank for its head, and for each entry
of the prescribed paths, read path by path, a weight and the tail and head of the arc the entry
names. The check `ok` asks that:

* no arc enters `s` or leaves `t`, every arc not leaving `s` has an arc into its tail, and every arc
  not entering `t` has an arc out of its head;
* the tail rank of every arc is below its head rank, arcs with the same tail have the same tail
  rank, and when the head of an arc is the tail of another arc, its head rank is the other arc's
  tail rank;
* every entry names an arc, with the listed tail and head;
* along each path the listed heads and tails chain from `s` to `t`, and the weights are equal and
  positive, and a path is empty only if `s = t`;
* the weights of the entries naming an arc sum to the flow of the arc.

The ranks give a rank function on vertices (`rankFun`): an arc's tail takes the arc's tail rank, and
a vertex that is no tail takes one more than the sum of the tail ranks, so every arc goes up in
rank and the arcs form an `s`–`t` DAG. Conversely, any rank function of an `s`–`t` DAG compresses
to ranks below twice the number of arcs (`compress`), and the weight of a nonempty path is at most
the flow of each of its arcs, so a yes-instance has a certificate of length quadratic in the
input.

## Main results

* `ok_sound`: a passing certificate gives a yes-instance.
* `ok_complete`: a yes-instance has a passing certificate with bounded entries.
* `kfwaDec_iff`: `kfwaDec x` holds exactly when some witness of length at most
  `30 (|x| + 1) ^ 2` passes `kfwaCheck x`.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Section 7, problem k-Flow Weight Assignment, and Theorem 16,
which states that the problem is NP-complete; the certificate and its check are derived here.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment

open FlowDecomposition MetaMathlibExt.BitstringEncoding MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ## Records and the check -/

/- An arc record: the tail `u`, head `v` and flow `c` of an arc, the rank `r` listed for its tail
and the rank `rh` listed for its head. -/
structure ARec where
  /- The tail. -/
  u : ℕ
  /- The head. -/
  v : ℕ
  /- The flow. -/
  c : ℕ
  /- The rank of the tail. -/
  r : ℕ
  /- The rank of the head. -/
  rh : ℕ
  deriving DecidableEq

/- An entry record: the position `pos` an entry names, whether it is the first (`fst`) and the
last (`lst`) entry of its path, and the weight `w`, tail `u` and head `v` that the certificate
lists for it. -/
structure ERec where
  /- The named position. -/
  pos : ℕ
  /- Whether the entry starts its path. -/
  fst : Bool
  /- Whether the entry ends its path. -/
  lst : Bool
  /- The listed weight. -/
  w : ℕ
  /- The listed tail. -/
  u : ℕ
  /- The listed head. -/
  v : ℕ
  deriving DecidableEq

/- The entries of a path, each marked as first when it is the head of the list and `b` is true,
and as last when nothing follows it. -/
def marks (b : Bool) : List ℕ → List (ℕ × Bool × Bool)
  | [] => []
  | a :: l => (a, b, l.isEmpty) :: marks false l

/- The entries of a path with their marks: the first is marked first, and each is marked last
when nothing follows it. -/
def tag (l : List ℕ) : List (ℕ × Bool × Bool) := marks true l

/- The entries of all paths, path by path, with their marks. -/
def flat (P : List (List ℕ)) : List (ℕ × Bool × Bool) := P.flatMap tag

/- The arc records of an arc list and lists of tail ranks and head ranks. -/
def arcRecs (A : List ((ℕ × ℕ) × ℕ)) (ρ ρh : List ℕ) : List ARec :=
  List.zipWith (fun a r => ⟨a.1.1, a.1.2, a.2, r.1, r.2⟩) A (List.zip ρ ρh)

/- The entry records of marked entries and lists of weights, tails and heads. -/
def entRecs (E : List (ℕ × Bool × Bool)) (W U V : List ℕ) : List ERec :=
  List.zipWith (fun o q => ⟨o.1, o.2.1, o.2.2, q.1, q.2.1, q.2.2⟩) E
    (List.zipWith (fun w q => (w, q)) W (List.zip U V))

/- The rank conditions between two arcs: equal tails have equal tail ranks, and when the head of
the first is the tail of the second, the head rank of the first is the tail rank of the second. -/
def pairOk (a b : ARec) : Bool :=
  (a.u != b.u || a.r == b.r) && (a.v != b.u || a.rh == b.r)

/- The conditions on one arc of the arc records `L`: its tail rank is below its head rank, its head
is not `s`, its tail is not `t`, its tail is `s` or the head of some arc, its head is `t` or the
tail of some arc, and it passes `pairOk` against every arc. -/
def arcOk (s t : ℕ) (L : List ARec) (a : ARec) : Bool :=
  decide (a.r < a.rh) && a.v != s && a.u != t && (a.u == s || L.any fun b => b.v == a.u) &&
    (a.v == t || L.any fun b => b.u == a.v) && L.all (pairOk a)

/- The conditions for the arc `a` at position `e`: every entry naming `e` lists the tail and head
of `a`, and the weights of these entries sum to the flow of `a`. -/
def flowAt (E : List ERec) (e : ℕ) (a : ARec) : Bool :=
  E.all (fun o => o.pos != e || (o.u == a.u && o.v == a.v)) &&
    ((E.filter fun o => o.pos == e).map ERec.w).sum == a.c

/- `flowAt` for every arc record, the first at position `e`. -/
def flowsOk (E : List ERec) : ℕ → List ARec → Bool
  | _, [] => true
  | e, a :: L => flowAt E e a && flowsOk E (e + 1) L

/- The path conditions on the entry records, read in order: every weight is positive, a first
entry lists the tail `s`, a last entry lists the head `t`, and an entry that is not last lists as
its head the tail of the next entry and has the weight of the next entry. -/
def walkOk (s t : ℕ) : List ERec → Bool
  | [] => true
  | o :: E => o.w != 0 && (!o.fst || o.u == s) &&
      (if o.lst then o.v == t else
        match E with
        | [] => false
        | o' :: _ => o.v == o'.u && o.w == o'.w) && walkOk s t E

/- A certificate: tail ranks and head ranks of the arcs, and the weights, tails and heads of the
entries. -/
abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/- The certificate check on decoded data. -/
def ok (s t : ℕ) (A : List ((ℕ × ℕ) × ℕ)) (P : List (List ℕ)) (c : Cert) : Bool :=
  c.1.length == A.length && c.2.1.length == A.length && c.2.2.1.length == (flat P).length &&
    c.2.2.2.1.length == (flat P).length && c.2.2.2.2.length == (flat P).length &&
    (arcRecs A c.1 c.2.1).all (arcOk s t (arcRecs A c.1 c.2.1)) &&
    (entRecs (flat P) c.2.2.1 c.2.2.2.1 c.2.2.2.2).all (fun o => decide (o.pos < A.length)) &&
    flowsOk (entRecs (flat P) c.2.2.1 c.2.2.2.1 c.2.2.2.2) 0 (arcRecs A c.1 c.2.1) &&
    walkOk s t (entRecs (flat P) c.2.2.1 c.2.2.2.1 c.2.2.2.2) &&
    (!(P.any List.isEmpty) || s == t)

/-- **A certificate check for k-Flow Weight Assignment.** For bit strings `x` and `w`,
`kfwaCheck x w` holds when `x` decodes as an instance `((s, t, A), P)` of `kfwaDec`, with source
`s`, sink `t`, arcs `A` with their flows and paths `P` given by arc positions, and `w` decodes as
five lists of naturals, a tail rank and a head rank for each arc and a weight, a tail and a head
for each entry of the paths read path by path, such that:

* every arc has its tail rank below its head rank, does not enter `s` or leave `t`, has an arc into
  its tail unless its tail is `s`, and has an arc out of its head unless its head is `t`;
* arcs with equal tails have equal tail ranks, and when the head of an arc is the tail of another
  arc, its head rank is the other arc's tail rank;
* every entry names an arc, whose tail and head it lists, and the weights of the entries naming an
  arc sum to its flow;
* along each path the weights are positive and equal, the first entry lists the tail `s`, the last
  entry lists the head `t`, and every other entry lists as its head the tail listed by the next
  entry;
* a path is empty only if `s = t`.

Source: introduced here. -/
def kfwaCheck (x w : List Bool) : Bool :=
  match bitDecode (α := NetworkCode × List (List ℕ)) x, bitDecode (α := Cert) w with
  | some ((s, t, A), P), some c => ok s t A P c
  | _, _ => false

/-! ## Basic facts about the records -/

theorem length_arcRecs {A : List ((ℕ × ℕ) × ℕ)} {ρ ρh : List ℕ} (h : ρ.length = A.length)
    (h' : ρh.length = A.length) : (arcRecs A ρ ρh).length = A.length := by
  simp [arcRecs, h, h']

theorem getElem_arcRecs {A : List ((ℕ × ℕ) × ℕ)} {ρ ρh : List ℕ} (i : ℕ) (hA : i < A.length)
    (hρ : i < ρ.length) (hρh : i < ρh.length) (hi : i < (arcRecs A ρ ρh).length) :
    (arcRecs A ρ ρh)[i] = ⟨A[i].1.1, A[i].1.2, A[i].2, ρ[i], ρh[i]⟩ := by
  simp [arcRecs]

theorem length_entRecs {E : List (ℕ × Bool × Bool)} {W U V : List ℕ} (hW : W.length = E.length)
    (hU : U.length = E.length) (hV : V.length = E.length) :
    (entRecs E W U V).length = E.length := by
  simp [entRecs, hW, hU, hV]

theorem getElem_entRecs {E : List (ℕ × Bool × Bool)} {W U V : List ℕ} (i : ℕ)
    (hE : i < E.length) (hW : i < W.length) (hU : i < U.length) (hV : i < V.length)
    (hi : i < (entRecs E W U V).length) :
    (entRecs E W U V)[i] = ⟨E[i].1, E[i].2.1, E[i].2.2, W[i], U[i], V[i]⟩ := by
  simp [entRecs]

theorem map_fst_marks (b : Bool) (l : List ℕ) : (marks b l).map Prod.fst = l := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [marks, ih]

theorem map_fst_tag (l : List ℕ) : (tag l).map Prod.fst = l := map_fst_marks true l

theorem length_marks (b : Bool) (l : List ℕ) : (marks b l).length = l.length := by
  simpa using congrArg List.length (map_fst_marks b l)

theorem length_tag (l : List ℕ) : (tag l).length = l.length := length_marks true l

theorem map_fst_flat (P : List (List ℕ)) : (flat P).map Prod.fst = P.flatten := by
  induction P with
  | nil => rfl
  | cons l P ih => simpa [flat, List.flatMap_cons, map_fst_tag] using ih

theorem length_flat (P : List (List ℕ)) : (flat P).length = (P.map List.length).sum := by
  simpa [List.length_flatten] using congrArg List.length (map_fst_flat P)

/- `flowsOk` from position `e` is `flowAt` at every later position. -/
theorem flowsOk_iff (E : List ERec) :
    ∀ (L : List ARec) (e : ℕ), flowsOk E e L = true ↔
      ∀ i (hi : i < L.length), flowAt E (e + i) L[i] = true
  | [], e => by simp [flowsOk]
  | a :: L, e => by
      rw [flowsOk, Bool.and_eq_true, flowsOk_iff E L (e + 1)]
      constructor
      · rintro ⟨h₀, h⟩ i hi
        rcases i with _ | i
        · simpa using h₀
        · have := h i (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · intro h
        refine ⟨h 0 (by simp), fun i hi => ?_⟩
        have := h (i + 1) (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-! ## Soundness: the DAG conditions -/

/- The rank of a vertex under arc records `L`: the rank of the first record with that tail, and
one more than the sum of all ranks if there is none. -/
def rankFun (L : List ARec) (x : ℕ) : ℕ :=
  match L.find? (fun b => b.u == x) with
  | some b => b.r
  | none => (L.map ARec.r).sum + 1

theorem rankFun_tail {s t : ℕ} {L : List ARec} (hL : L.all (arcOk s t L) = true) {a : ARec}
    (ha : a ∈ L) : rankFun L a.u = a.r := by
  unfold rankFun
  cases h : L.find? (fun b => b.u == a.u) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h a ha)
  | some b =>
    have hb := List.mem_of_find?_eq_some h
    have hbu : b.u = a.u := by simpa using List.find?_some h
    have hab : pairOk a b = true := by
      have := List.all_eq_true.1 hL a ha
      simp only [arcOk, Bool.and_eq_true, List.all_eq_true] at this
      exact this.2 b hb
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hab
    simp only
    rcases hab.1 with h' | h'
    · exact absurd hbu.symm h'
    · exact h'.symm

theorem rankFun_head {s t : ℕ} {L : List ARec} (hL : L.all (arcOk s t L) = true) {a : ARec}
    (ha : a ∈ L) : a.r < rankFun L a.v := by
  unfold rankFun
  cases h : L.find? (fun b => b.u == a.v) with
  | none =>
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := ARec.r) ha)
    simp only
    omega
  | some b =>
    have hb := List.mem_of_find?_eq_some h
    have hbu : b.u = a.v := by simpa using List.find?_some h
    have hab : pairOk a b = true := by
      have := List.all_eq_true.1 hL a ha
      simp only [arcOk, Bool.and_eq_true, List.all_eq_true] at this
      exact this.2 b hb
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hab
    simp only
    have hlt : a.r < a.rh := by
      have := List.all_eq_true.1 hL a ha
      simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.1.1.1
    rcases hab.2 with h' | h'
    · exact absurd hbu.symm h'
    · omega

theorem lt_len {A : List ((ℕ × ℕ) × ℕ)} {ρ : List ℕ} (hρ : ρ.length = A.length)
    (e : Fin A.length) : e.1 < ρ.length := by
  rw [hρ]; exact e.2

theorem arcRecs_getElem_mem {A : List ((ℕ × ℕ) × ℕ)} {ρ ρh : List ℕ} (hρ : ρ.length = A.length)
    (hρh : ρh.length = A.length) (e : Fin A.length) :
    (⟨arcTail A e, arcHead A e, arcFlow A e, ρ[e.1]'(lt_len hρ e), ρh[e.1]'(lt_len hρh e)⟩ :
      ARec) ∈ arcRecs A ρ ρh := by
  have hi : e.1 < (arcRecs A ρ ρh).length := by rw [length_arcRecs hρ hρh]; exact e.2
  have := List.getElem_mem hi
  rwa [getElem_arcRecs e.1 e.2 (lt_len hρ e) (lt_len hρh e) hi] at this

theorem exists_of_mem_arcRecs {A : List ((ℕ × ℕ) × ℕ)} {ρ ρh : List ℕ}
    (hρ : ρ.length = A.length) (hρh : ρh.length = A.length) {b : ARec}
    (hb : b ∈ arcRecs A ρ ρh) :
    ∃ e : Fin A.length,
      b = ⟨arcTail A e, arcHead A e, arcFlow A e, ρ[e.1]'(lt_len hρ e),
        ρh[e.1]'(lt_len hρh e)⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hiA : i < A.length := by rwa [length_arcRecs hρ hρh] at hi
  exact ⟨⟨i, hiA⟩, getElem_arcRecs i hiA (by rw [hρ]; exact hiA) (by rw [hρh]; exact hiA) hi⟩

/- **The DAG conditions from the arc checks.** If every arc record passes `arcOk`, the arcs form
an `s`–`t` DAG. -/
theorem isSTDag_of_arcOk {s t : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {ρ ρh : List ℕ}
    (hρ : ρ.length = A.length) (hρh : ρh.length = A.length)
    (h : (arcRecs A ρ ρh).all (arcOk s t (arcRecs A ρ ρh)) = true) :
    IsSTDag (arcTail A) (arcHead A) s t := by
  set L := arcRecs A ρ ρh with hLdef
  have hok : ∀ e : Fin A.length, arcOk s t L ⟨arcTail A e, arcHead A e, arcFlow A e,
      ρ[e.1]'(lt_len hρ e), ρh[e.1]'(lt_len hρh e)⟩ = true :=
    fun e => List.all_eq_true.1 h _ (arcRecs_getElem_mem hρ hρh e)
  have hparts : ∀ e : Fin A.length, arcHead A e ≠ s ∧ arcTail A e ≠ t ∧
      (arcTail A e = s ∨ ∃ b ∈ L, b.v = arcTail A e) ∧
      (arcHead A e = t ∨ ∃ b ∈ L, b.u = arcHead A e) := by
    intro e
    have := hok e
    simp only [arcOk, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true] at this
    exact ⟨this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2⟩
  refine ⟨⟨rankFun L, fun e => ?_⟩, fun e => (hparts e).1, fun e => (hparts e).2.1,
    fun e he => ?_, fun e he => ?_⟩
  · have hm := arcRecs_getElem_mem hρ hρh e
    have h₁ := rankFun_tail h hm
    have h₂ := rankFun_head h hm
    simp only at h₁ h₂
    omega
  · rcases (hparts e).2.2.1 with h' | ⟨b, hb, hbv⟩
    · exact absurd h' he
    · obtain ⟨e', rfl⟩ := exists_of_mem_arcRecs hρ hρh hb
      exact ⟨e', hbv⟩
  · rcases (hparts e).2.2.2 with h' | ⟨b, hb, hbu⟩
    · exact absurd h' he
    · obtain ⟨e', rfl⟩ := exists_of_mem_arcRecs hρ hρh hb
      exact ⟨e', hbu⟩

/-! ## Soundness: the paths -/

theorem entRecs_append {E₁ E₂ : List (ℕ × Bool × Bool)} {W U V : List ℕ}
    (hW : W.length = E₁.length + E₂.length) (hU : U.length = E₁.length + E₂.length)
    (hV : V.length = E₁.length + E₂.length) :
    entRecs (E₁ ++ E₂) W U V = entRecs E₁ (W.take E₁.length) (U.take E₁.length)
      (V.take E₁.length) ++ entRecs E₂ (W.drop E₁.length) (U.drop E₁.length)
      (V.drop E₁.length) := by
  unfold entRecs
  conv_lhs => rw [← List.take_append_drop E₁.length W, ← List.take_append_drop E₁.length U,
    ← List.take_append_drop E₁.length V]
  rw [List.zip_append (by simp [hU, hV]), List.zipWith_append (by simp [hW, hU, hV]),
    List.zipWith_append (by simp [hW, hU, hV])]

theorem walkOk_append (s t : ℕ) :
    ∀ (B R : List ERec), (∀ o ∈ B.getLast?, o.lst = true) →
      walkOk s t (B ++ R) = (walkOk s t B && walkOk s t R)
  | [], R, _ => by simp [walkOk]
  | [o], R, h => by
      have : o.lst = true := h o (by simp)
      simp [walkOk, this, Bool.and_assoc]
  | o :: o' :: B, R, h => by
      have ih := walkOk_append s t (o' :: B) R (by simpa using h)
      simp only [List.cons_append, walkOk] at ih ⊢
      rw [ih]
      cases o.lst <;> simp [Bool.and_assoc]

theorem walk_block {s t : ℕ} {τ η : ℕ → ℕ} :
    ∀ (l : List ℕ) (b : Bool) (a : ℕ) (W U V : List ℕ),
      W.length = l.length + 1 → U.length = l.length + 1 → V.length = l.length + 1 →
      (∀ o ∈ entRecs (marks b (a :: l)) W U V, o.u = τ o.pos ∧ o.v = η o.pos) →
      walkOk s t (entRecs (marks b (a :: l)) W U V) = true →
      (b = true → τ a = s) ∧ (a :: l).IsChain (fun x y => η x = τ y) ∧
        η ((a :: l).getLast (by simp)) = t ∧
        ∃ w₀, w₀ ≠ 0 ∧ W = List.replicate (l.length + 1) w₀
  | [], b, a, W, U, V, hW, hU, hV, hc, hw => by
      obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 hW
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hU
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hV
      have hc' := hc ⟨a, b, true, w, u, v⟩ (by simp [entRecs, marks])
      simp only at hc'
      simp only [entRecs, marks, List.isEmpty_nil, List.zip_cons_cons, List.zip_nil_right,
        List.zipWith_cons_cons, List.zipWith_nil_right, walkOk, Bool.and_true, Bool.and_eq_true,
        bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, ite_true] at hw
      refine ⟨fun hb => ?_, List.isChain_singleton _, ?_, w, hw.1.1, rfl⟩
      · rcases hw.1.2 with h | h
        · simp [hb] at h
        · rw [← hc'.1, h]
      · simpa [hc'.2] using hw.2
  | a' :: l, b, a, W, U, V, hW, hU, hV, hc, hw => by
      obtain ⟨w, W', rfl⟩ := List.exists_cons_of_length_eq_add_one hW
      obtain ⟨u, U', rfl⟩ := List.exists_cons_of_length_eq_add_one hU
      obtain ⟨v, V', rfl⟩ := List.exists_cons_of_length_eq_add_one hV
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hW hU hV
      have hsplit : entRecs (marks b (a :: a' :: l)) (w :: W') (u :: U') (v :: V') =
          ⟨a, b, false, w, u, v⟩ :: entRecs (marks false (a' :: l)) W' U' V' := by
        simp [entRecs, marks]
      rw [hsplit] at hc hw
      have hc₀ := hc _ List.mem_cons_self
      simp only at hc₀
      have hrest := fun o ho => hc o (List.mem_cons_of_mem _ ho)
      obtain ⟨w₁, W'', rfl⟩ := List.exists_cons_of_length_eq_add_one hW
      obtain ⟨u₁, U'', rfl⟩ := List.exists_cons_of_length_eq_add_one hU
      obtain ⟨v₁, V'', rfl⟩ := List.exists_cons_of_length_eq_add_one hV
      have hnext : entRecs (marks false (a' :: l)) (w₁ :: W'') (u₁ :: U'') (v₁ :: V'') =
          ⟨a', false, l.isEmpty, w₁, u₁, v₁⟩ :: entRecs (marks false l) W'' U'' V'' := by
        simp [entRecs, marks]
      have hc₁ := hrest ⟨a', false, l.isEmpty, w₁, u₁, v₁⟩ (by rw [hnext]; exact List.mem_cons_self)
      simp only at hc₁
      simp only [walkOk, Bool.and_eq_true] at hw
      obtain ⟨⟨⟨hw0, hfst⟩, hlink⟩, hw'⟩ := hw
      rw [hnext] at hlink
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hlink
      obtain ⟨_, hchain, hlast, w₀, hw₀, hW₀⟩ :=
        walk_block l false a' (w₁ :: W'') (u₁ :: U'') (v₁ :: V'') (by simpa using hW)
          (by simpa using hU) (by simpa using hV) hrest hw'
      refine ⟨fun hb => ?_, ?_, ?_, w₀, hw₀, ?_⟩
      · simp only [hb, Bool.not_true, Bool.false_or, beq_iff_eq] at hfst
        rw [← hc₀.1, hfst]
      · refine List.IsChain.cons_cons ?_ hchain
        rw [← hc₀.2, ← hc₁.1, hlink.1]
      · simpa using hlast
      · have : w₁ = w₀ := by simpa [List.replicate_succ] using congrArg List.head? hW₀
        rw [hW₀, ← this, ← hlink.2]
        simp [List.replicate_succ]

theorem sum_filter_pos_of_const {w₀ : ℕ} (e : ℕ) :
    ∀ R : List ERec, (∀ o ∈ R, o.w = w₀) →
      ((R.filter fun o => o.pos == e).map ERec.w).sum = w₀ * (R.map ERec.pos).count e
  | [], _ => by simp
  | o :: R, h => by
      have ih := sum_filter_pos_of_const e R (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
      have ho := h o List.mem_cons_self
      by_cases hoe : o.pos = e
      · simp [hoe, ih, ho, Nat.mul_add, Nat.add_comm]
      · simp [hoe, ih]

theorem map_pos_entRecs {E : List (ℕ × Bool × Bool)} {W U V : List ℕ}
    (hW : W.length = E.length) (hU : U.length = E.length) (hV : V.length = E.length) :
    (entRecs E W U V).map ERec.pos = E.map Prod.fst := by
  apply List.ext_getElem
  · simp [length_entRecs hW hU hV]
  · intro i h₁ h₂
    simp only [List.getElem_map]
    rw [getElem_entRecs i (by simpa using h₂) (by rw [hW]; simpa using h₂)
      (by rw [hU]; simpa using h₂) (by rw [hV]; simpa using h₂)]

theorem w_of_mem_entRecs_replicate {E : List (ℕ × Bool × Bool)} {U V : List ℕ} {w₀ : ℕ}
    (hU : U.length = E.length) (hV : V.length = E.length) {o : ERec}
    (ho : o ∈ entRecs E (List.replicate E.length w₀) U V) : o.w = w₀ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
  have hiE : i < E.length := by
    rwa [length_entRecs (by simp) hU hV] at hi
  rw [getElem_entRecs i hiE (by simpa using hiE) (by rwa [hU]) (by rwa [hV])]
  simp

theorem last_marks_lst (b : Bool) : ∀ (l : List ℕ), ∀ o ∈ (marks b l).getLast?, o.2.2 = true
  | [] => by simp [marks]
  | [a] => by simp [marks]
  | a :: a' :: l => by
      intro o ho
      have := last_marks_lst false (a' :: l) o (by simpa [marks] using ho)
      exact this

theorem last_entRecs_lst {E : List (ℕ × Bool × Bool)} {W U V : List ℕ}
    (hW : W.length = E.length) (hU : U.length = E.length) (hV : V.length = E.length)
    (h : ∀ o ∈ E.getLast?, o.2.2 = true) : ∀ o ∈ (entRecs E W U V).getLast?, o.lst = true := by
  intro o ho
  rw [List.getLast?_eq_getElem?] at ho
  have hlen := length_entRecs hW hU hV
  rcases Nat.eq_zero_or_pos E.length with h0 | hpos
  · simp [hlen, h0] at ho
  · have hi : (entRecs E W U V).length - 1 < (entRecs E W U V).length := by omega
    rw [List.getElem?_eq_getElem hi, Option.mem_def, Option.some_inj] at ho
    subst ho
    rw [getElem_entRecs _ (by omega) (by omega) (by omega) (by omega)]
    refine h _ ?_
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [hlen]

/- **The paths from the path checks.** If the entry records pass `walkOk`, list the tails and
heads `τ` and `η` of their positions, and an empty path forces `s = t`, then every path is a walk
from `s` to `t` for `τ` and `η`, and there are positive path weights whose occurrence-weighted
counts give, at every position, the sum of the weights of the entries naming it. -/
theorem paths_sound {s t : ℕ} {τ η : ℕ → ℕ} :
    ∀ (P : List (List ℕ)) (W U V : List ℕ),
      W.length = (flat P).length → U.length = (flat P).length → V.length = (flat P).length →
      (∀ o ∈ entRecs (flat P) W U V, o.u = τ o.pos ∧ o.v = η o.pos) →
      walkOk s t (entRecs (flat P) W U V) = true →
      (P.any List.isEmpty = true → s = t) →
      (∀ l ∈ P, IsArcWalk τ η s t l) ∧
        ∃ ws : List ℕ, ws.length = P.length ∧ (∀ w ∈ ws, 0 < w) ∧
          ∀ e, (((entRecs (flat P) W U V).filter fun o => o.pos == e).map ERec.w).sum =
            (List.zipWith (fun w l => w * l.count e) ws P).sum
  | [], W, U, V, _, _, _, _, _, _ => by
      refine ⟨by simp, [], rfl, by simp, fun e => ?_⟩
      simp [flat, entRecs]
  | l :: P, W, U, V, hW, hU, hV, hc, hw, he => by
      have hflat : flat (l :: P) = tag l ++ flat P := by simp [flat]
      have hlen : (flat (l :: P)).length = (tag l).length + (flat P).length := by
        rw [hflat, List.length_append]
      rw [hflat]
      rw [hflat] at hc hw
      rw [hlen] at hW hU hV
      rw [entRecs_append hW hU hV] at hc hw ⊢
      set k := (tag l).length with hk
      have hWb : (W.take k).length = k := by simp [hW]
      have hUb : (U.take k).length = k := by simp [hU]
      have hVb : (V.take k).length = k := by simp [hV]
      have hWr : (W.drop k).length = (flat P).length := by simp [hW]
      have hUr : (U.drop k).length = (flat P).length := by simp [hU]
      have hVr : (V.drop k).length = (flat P).length := by simp [hV]
      rw [walkOk_append _ _ _ _ (last_entRecs_lst hWb hUb hVb (last_marks_lst true l))] at hw
      simp only [Bool.and_eq_true] at hw
      have hcb := fun o ho => hc o (List.mem_append_left _ ho)
      have hcr := fun o ho => hc o (List.mem_append_right _ ho)
      obtain ⟨hwalks, ws, hws, hpos, hsum⟩ := paths_sound P (W.drop k) (U.drop k) (V.drop k)
        hWr hUr hVr hcr hw.2 (fun h => he (by simp [h]))
      cases l with
      | nil =>
        refine ⟨?_, 1 :: ws, by simp [hws], ?_, fun e => ?_⟩
        · intro l' hl'
          rcases List.mem_cons.1 hl' with rfl | hl'
          · exact ⟨fun _ => he (by simp), by simp, by simp, by simp⟩
          · exact hwalks l' hl'
        · intro w hw'
          rcases List.mem_cons.1 hw' with rfl | hw'
          · exact Nat.one_pos
          · exact hpos w hw'
        · simp only [List.filter_append, List.map_append, List.sum_append, hsum,
            List.zipWith_cons_cons, List.sum_cons, List.count_nil, Nat.mul_zero, Nat.zero_add]
          simp [hk, tag, marks, entRecs]
      | cons a l' =>
        have hk' : k = l'.length + 1 := by simp [hk, length_tag]
        obtain ⟨hs, hchain, hlast, w₀, hw₀, hW₀⟩ :=
          walk_block (s := s) (t := t) l' true a (W.take k) (U.take k) (V.take k)
            (by rw [hWb, hk']) (by rw [hUb, hk']) (by rw [hVb, hk']) hcb hw.1
        refine ⟨?_, w₀ :: ws, by simp [hws], ?_, fun e => ?_⟩
        · intro l'' hl''
          rcases List.mem_cons.1 hl'' with rfl | hl''
          · refine ⟨by simp, ?_, hchain, ?_⟩
            · simpa using hs rfl
            · intro x hx
              simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil a l'), Option.mem_def,
                Option.some_inj] at hx
              rw [← hx]; exact hlast
          · exact hwalks l'' hl''
        · intro w hw'
          rcases List.mem_cons.1 hw' with rfl | hw'
          · exact Nat.pos_of_ne_zero hw₀
          · exact hpos w hw'
        · simp only [List.filter_append, List.map_append, List.sum_append, hsum,
            List.zipWith_cons_cons, List.sum_cons]
          congr 1
          have hconst : ∀ o ∈ entRecs (tag (a :: l')) (W.take k) (U.take k) (V.take k),
              o.w = w₀ := by
            intro o ho
            rw [hW₀, ← hk', hk] at ho
            exact w_of_mem_entRecs_replicate (by rw [hUb]) (by rw [hVb]) ho
          rw [sum_filter_pos_of_const e _ hconst, map_pos_entRecs (by rw [hWb]) (by rw [hUb])
            (by rw [hVb]), map_fst_tag]

/-! ## Soundness -/

/- The tail of the arc at a position, `0` past the end. -/
def tailN (A : List ((ℕ × ℕ) × ℕ)) (a : ℕ) : ℕ := (A.getD a ((0, 0), 0)).1.1

/- The head of the arc at a position, `0` past the end. -/
def headN (A : List ((ℕ × ℕ) × ℕ)) (a : ℕ) : ℕ := (A.getD a ((0, 0), 0)).1.2

theorem tailN_comp_val (A : List ((ℕ × ℕ) × ℕ)) : tailN A ∘ Fin.val = arcTail A := by
  funext e; simp [tailN, arcTail]

theorem headN_comp_val (A : List ((ℕ × ℕ) × ℕ)) : headN A ∘ Fin.val = arcHead A := by
  funext e; simp [headN, arcHead]

theorem isArcWalk_map {V E E' : Type*} (tail head : E → V) (f : E' → E) (o d : V)
    (l : List E') :
    IsArcWalk tail head o d (l.map f) ↔ IsArcWalk (tail ∘ f) (head ∘ f) o d l := by
  simp [IsArcWalk, List.isChain_map, List.head?_map, List.getLast?_map]

theorem sum_zipWith_eq (f : ℕ → List ℕ → ℕ) :
    ∀ (n : ℕ) (ws : List ℕ) (P : List (List ℕ)) (h₁ : ws.length = n) (h₂ : P.length = n),
      (List.zipWith f ws P).sum =
        ∑ i : Fin n, f (ws[i.1]'(by rw [h₁]; exact i.2)) (P[i.1]'(by rw [h₂]; exact i.2))
  | 0, [], [], _, _ => by simp
  | n + 1, w :: ws, l :: P, h₁, h₂ => by
      rw [List.zipWith_cons_cons, List.sum_cons,
        sum_zipWith_eq f n ws P (by simpa using h₁) (by simpa using h₂), Fin.sum_univ_succ]
      simp

/- **Soundness.** Decoded data that pass `ok` form a yes-instance of k-Flow Weight Assignment:
the arcs form an `s`–`t` DAG, the path entries are positions of arcs, and the paths have a weight
assignment for the flow. -/
theorem ok_sound {s t : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {P : List (List ℕ)} {c : Cert}
    (h : ok s t A P c = true) :
    IsSTDag (arcTail A) (arcHead A) s t ∧
      ∃ p : Fin P.length → List (Fin A.length), (∀ j, (p j).map Fin.val = P.get j) ∧
        HasWeightAssignment (arcTail A) (arcHead A) s t (arcFlow A) p := by
  obtain ⟨ρ, ρh, W, U, V⟩ := c
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hρ, hρh⟩, hW⟩, hU⟩, hV⟩, harcs⟩, hpos⟩, hflows⟩, hwalk⟩, hempty⟩ := h
  set L := arcRecs A ρ ρh with hL
  set E := entRecs (flat P) W U V with hE
  have hLlen : L.length = A.length := length_arcRecs hρ hρh
  have hdag := isSTDag_of_arcOk hρ hρh (List.all_eq_true.2 harcs)
  have hfl := (flowsOk_iff E L 0).1 hflows
  have hcons : ∀ o ∈ E, o.u = tailN A o.pos ∧ o.v = headN A o.pos := by
    intro o ho
    have hp := hpos o ho
    have hf := hfl o.pos (by rw [hLlen]; exact hp)
    simp only [Nat.zero_add, flowAt, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hf
    rcases hf.1 o ho with h' | h'
    · exact absurd rfl h'
    · rw [getElem_arcRecs o.pos hp (by rw [hρ]; exact hp) (by rw [hρh]; exact hp)] at h'
      simp only [tailN, headN, List.getD_eq_getElem _ _ hp]
      exact h'
  obtain ⟨hwalks, ws, hws, hwpos, hsum⟩ := paths_sound (τ := tailN A) (η := headN A) P W U V
    hW hU hV hcons hwalk (fun h' => by
      rcases hempty with h'' | h''
      · simp [h'] at h''
      · exact h'')
  have hmem : ∀ j : Fin P.length, ∀ a ∈ P.get j, a < A.length := by
    intro j a ha
    have : a ∈ E.map ERec.pos := by
      rw [map_pos_entRecs hW hU hV, map_fst_flat]
      exact List.mem_flatten.2 ⟨_, List.get_mem P j, ha⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 this
    exact hpos o ho
  let p : Fin P.length → List (Fin A.length) := fun j =>
    (P.get j).pmap (fun a ha => ⟨a, ha⟩) (hmem j)
  have hp : ∀ j, (p j).map Fin.val = P.get j := by
    intro j
    simp [p, List.map_pmap]
  refine ⟨hdag, p, hp, fun i => ws[i.1]'(by rw [hws]; exact i.2), ?_⟩
  rw [isFlowDecomposition_iff]
  refine ⟨fun i => ?_, fun i => hwpos _ (List.getElem_mem _), fun e => ?_⟩
  · rw [← tailN_comp_val, ← headN_comp_val, ← isArcWalk_map, hp]
    exact hwalks _ (List.get_mem P i)
  · have hf := hfl e.1 (by rw [hLlen]; exact e.2)
    simp only [Nat.zero_add, flowAt, Bool.and_eq_true, beq_iff_eq] at hf
    rw [getElem_arcRecs e.1 e.2 (lt_len hρ e) (lt_len hρh e)] at hf
    simp only at hf
    have h₁ : arcFlow A e = (A[e.1]).2 := rfl
    rw [h₁, ← hf.2, hsum e.1, sum_zipWith_eq _ P.length ws P hws rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← List.count_map_of_injective _ _ Fin.val_injective, hp]
    rfl

/-! ## Completeness -/

theorem entRecs_append' {E₁ E₂ : List (ℕ × Bool × Bool)} {W₁ W₂ U₁ U₂ V₁ V₂ : List ℕ}
    (hW : W₁.length = E₁.length) (hU : U₁.length = E₁.length) (hV : V₁.length = E₁.length) :
    entRecs (E₁ ++ E₂) (W₁ ++ W₂) (U₁ ++ U₂) (V₁ ++ V₂) =
      entRecs E₁ W₁ U₁ V₁ ++ entRecs E₂ W₂ U₂ V₂ := by
  unfold entRecs
  rw [List.zip_append (by rw [hU, hV]), List.zipWith_append (by simp [hW, hU, hV]),
    List.zipWith_append (by simp [hW, hU, hV])]

theorem walk_block_complete {s t : ℕ} {τ η : ℕ → ℕ} {w₀ : ℕ} (hw₀ : w₀ ≠ 0) :
    ∀ (l : List ℕ) (b : Bool) (a : ℕ), (b = true → τ a = s) →
      (a :: l).IsChain (fun x y => η x = τ y) → η ((a :: l).getLast (by simp)) = t →
      walkOk s t (entRecs (marks b (a :: l)) (List.replicate (l.length + 1) w₀)
        ((a :: l).map τ) ((a :: l).map η)) = true
  | [], b, a, hs, _, ht => by
      have ht' : η a = t := by simpa using ht
      cases b <;> simp_all [entRecs, marks, walkOk]
  | a' :: l, b, a, hs, hc, ht => by
      have hrest := walk_block_complete (s := s) (t := t) hw₀ l false a' (by simp) hc.tail
        (by simpa using ht)
      have hlink : η a = τ a' := (List.isChain_cons_cons.1 hc).1
      have hsplit : entRecs (marks b (a :: a' :: l)) (List.replicate (l.length + 2) w₀)
          ((a :: a' :: l).map τ) ((a :: a' :: l).map η) =
          ⟨a, b, false, w₀, τ a, η a⟩ :: entRecs (marks false (a' :: l))
            (List.replicate (l.length + 1) w₀) ((a' :: l).map τ) ((a' :: l).map η) := by
        simp [entRecs, marks, List.replicate_succ]
      have hnext : entRecs (marks false (a' :: l)) (List.replicate (l.length + 1) w₀)
          ((a' :: l).map τ) ((a' :: l).map η) =
          ⟨a', false, l.isEmpty, w₀, τ a', η a'⟩ :: entRecs (marks false l)
            (List.replicate l.length w₀) (l.map τ) (l.map η) := by
        simp [entRecs, marks, List.replicate_succ]
      simp only [List.length_cons] at hsplit ⊢
      rw [hsplit]
      simp only [walkOk, hrest, Bool.and_true]
      rw [hnext]
      cases b <;> simp_all

/- The weights of the entries: each path's weight once for each of its entries. -/
def blockW (ws : List ℕ) (P : List (List ℕ)) : List ℕ :=
  (List.zipWith (fun w l => List.replicate l.length w) ws P).flatten

theorem length_blockW : ∀ (ws : List ℕ) (P : List (List ℕ)), ws.length = P.length →
    (blockW ws P).length = (flat P).length
  | [], [], _ => by simp [blockW, flat]
  | w :: ws, l :: P, h => by
      have := length_blockW ws P (by simpa using h)
      simp only [blockW, List.zipWith_cons_cons, List.flatten_cons, List.length_append,
        List.length_replicate] at this ⊢
      simp [this, flat, length_tag]

theorem length_flatten_map_eq (P : List (List ℕ)) (f : ℕ → ℕ) :
    (P.flatten.map f).length = (flat P).length := by
  rw [List.length_map, ← map_fst_flat, List.length_map]

/- **The path checks from walks.** Positive weights on walks from `s` to `t` give entry records,
with each path's weight on its entries and the tails and heads `τ` and `η` of the positions, that
pass `walkOk`, and the sum of the weights of the entries naming a position is the
occurrence-weighted count. -/
theorem paths_complete {s t : ℕ} {τ η : ℕ → ℕ} :
    ∀ (P : List (List ℕ)) (ws : List ℕ), ws.length = P.length → (∀ w ∈ ws, 0 < w) →
      (∀ l ∈ P, IsArcWalk τ η s t l) →
      walkOk s t (entRecs (flat P) (blockW ws P) (P.flatten.map τ) (P.flatten.map η)) = true ∧
        ∀ e, (((entRecs (flat P) (blockW ws P) (P.flatten.map τ) (P.flatten.map η)).filter
          fun o => o.pos == e).map ERec.w).sum = (List.zipWith (fun w l => w * l.count e) ws P).sum
  | [], [], _, _, _ => by simp [flat, entRecs, walkOk]
  | l :: P, w :: ws, hlen, hpos, hwalk => by
      obtain ⟨ih₁, ih₂⟩ := paths_complete P ws (by simpa using hlen)
        (fun w' hw' => hpos w' (List.mem_cons_of_mem _ hw'))
        (fun l' hl' => hwalk l' (List.mem_cons_of_mem _ hl'))
      have hsplit : entRecs (flat (l :: P)) (blockW (w :: ws) (l :: P))
          ((l :: P).flatten.map τ) ((l :: P).flatten.map η) =
          entRecs (tag l) (List.replicate l.length w) (l.map τ) (l.map η) ++
            entRecs (flat P) (blockW ws P) (P.flatten.map τ) (P.flatten.map η) := by
        have h₁ : flat (l :: P) = tag l ++ flat P := by simp [flat]
        have h₂ : blockW (w :: ws) (l :: P) = List.replicate l.length w ++ blockW ws P := by
          simp [blockW]
        rw [h₁, h₂, List.flatten_cons, List.map_append, List.map_append,
          entRecs_append' (by simp [length_tag]) (by simp [length_tag]) (by simp [length_tag])]
      have hw := hpos w List.mem_cons_self
      rw [hsplit]
      have hconst : ∀ o ∈ entRecs (tag l) (List.replicate l.length w) (l.map τ) (l.map η),
          o.w = w := by
        intro o ho
        rw [← length_tag l] at ho
        exact w_of_mem_entRecs_replicate (by simp [length_tag]) (by simp [length_tag]) ho
      refine ⟨?_, fun e => ?_⟩
      · rw [walkOk_append _ _ _ _ (last_entRecs_lst (E := tag l) (by simp [length_tag])
          (by simp [length_tag]) (by simp [length_tag]) (last_marks_lst true l)), ih₁,
          Bool.and_true]
        cases l with
        | nil => simp [tag, marks, entRecs, walkOk]
        | cons a l' =>
          obtain ⟨_, hhead, hchain, hlast⟩ := hwalk (a :: l') List.mem_cons_self
          exact walk_block_complete (Nat.pos_iff_ne_zero.1 hw) l' true a
            (fun _ => hhead a (by simp)) hchain
            (hlast _ (List.getLast?_eq_some_getLast (List.cons_ne_nil a l')))
      · rw [List.filter_append, List.map_append, List.sum_append, ih₂ e,
          sum_filter_pos_of_const e _ hconst,
          map_pos_entRecs (by simp [length_tag]) (by simp [length_tag]) (by simp [length_tag]),
          map_fst_tag]
        simp

/- The rank values of the arc endpoints under a rank function `r`. -/
def rankSet (r : ℕ → ℕ) (A : List ((ℕ × ℕ) × ℕ)) : Finset ℕ :=
  (A.map (fun a => r a.1.1) ++ A.map (fun a => r a.1.2)).toFinset

/- The compressed rank of a vertex: the number of endpoint rank values below its rank. -/
def compress (r : ℕ → ℕ) (A : List ((ℕ × ℕ) × ℕ)) (x : ℕ) : ℕ :=
  ((rankSet r A).filter (· < r x)).card

theorem compress_lt {r : ℕ → ℕ} {A : List ((ℕ × ℕ) × ℕ)} {x y : ℕ} (hx : r x ∈ rankSet r A)
    (h : r x < r y) : compress r A x < compress r A y := by
  unfold compress
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨r x, Finset.mem_filter.2 ⟨hx, h⟩, fun h' => lt_irrefl _ (Finset.mem_filter.1 h').2⟩
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩

theorem compress_le (r : ℕ → ℕ) (A : List ((ℕ × ℕ) × ℕ)) (x : ℕ) :
    compress r A x ≤ 2 * A.length := by
  unfold compress rankSet
  refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
  simp [two_mul]

/- The certificate built from a rank function `r` and path weights `ws`. -/
def certOf (r : ℕ → ℕ) (A : List ((ℕ × ℕ) × ℕ)) (P : List (List ℕ)) (ws : List ℕ) : Cert :=
  (A.map (fun a => compress r A a.1.1), A.map (fun a => compress r A a.1.2), blockW ws P,
    P.flatten.map (tailN A), P.flatten.map (headN A))

theorem cons_of_mem_entRecs_flat {P : List (List ℕ)} {W : List ℕ} {τ η : ℕ → ℕ}
    (hW : W.length = (flat P).length) {o : ERec}
    (ho : o ∈ entRecs (flat P) W (P.flatten.map τ) (P.flatten.map η)) :
    o.u = τ o.pos ∧ o.v = η o.pos := by
  have hU := length_flatten_map_eq P τ
  have hV := length_flatten_map_eq P η
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ho
  have hkE : k < (flat P).length := by rwa [length_entRecs hW hU hV] at hk
  have hkF : k < P.flatten.length := by rw [← map_fst_flat, List.length_map]; exact hkE
  have hfst : (flat P)[k].1 = P.flatten[k] := by
    have := congrArg (fun l => l[k]?) (map_fst_flat P)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hkE,
      List.getElem?_eq_getElem hkF, Option.map_some, Option.some_inj] at this
    exact this
  rw [getElem_entRecs k hkE (by rwa [hW]) (by rwa [hU]) (by rwa [hV])]
  change (P.flatten.map τ)[k] = τ (flat P)[k].1 ∧ (P.flatten.map η)[k] = η (flat P)[k].1
  rw [List.getElem_map, List.getElem_map, hfst]
  exact ⟨rfl, rfl⟩

theorem mem_blockW : ∀ (ws : List ℕ) (P : List (List ℕ)) (x : ℕ), x ∈ blockW ws P →
    ∃ i, ∃ (hi : i < P.length) (hw : i < ws.length), P[i] ≠ [] ∧ x = ws[i]
  | [], _, x, hx => by simp [blockW] at hx
  | _ :: _, [], x, hx => by simp [blockW] at hx
  | w :: ws, l :: P, x, hx => by
      simp only [blockW, List.zipWith_cons_cons, List.flatten_cons, List.mem_append,
        List.mem_replicate] at hx
      rcases hx with ⟨hl, rfl⟩ | hx
      · exact ⟨0, by simp, by simp, by simpa [List.length_pos_iff] using hl, rfl⟩
      · obtain ⟨i, hi, hw, hne, rfl⟩ := mem_blockW ws P x hx
        exact ⟨i + 1, by simpa using hi, by simpa using hw, by simpa using hne, by simp⟩

/- **Completeness.** A yes-instance of k-Flow Weight Assignment has a certificate that passes
`ok`, with ranks at most twice the number of arcs, each weight at most the flow of some arc, and
each listed tail and head a tail and head of some arc. -/
theorem ok_complete {s t : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {P : List (List ℕ)}
    (hdag : IsSTDag (arcTail A) (arcHead A) s t) {p : Fin P.length → List (Fin A.length)}
    (hp : ∀ j, (p j).map Fin.val = P.get j)
    (hw : HasWeightAssignment (arcTail A) (arcHead A) s t (arcFlow A) p) :
    ∃ c : Cert, ok s t A P c = true ∧ (∀ x ∈ c.1, x ≤ 2 * A.length) ∧
      (∀ x ∈ c.2.1, x ≤ 2 * A.length) ∧
      (∀ x ∈ c.2.2.1, ∃ a ∈ A, x ≤ a.2) ∧ (∀ x ∈ c.2.2.2.1, ∃ a ∈ A, x = a.1.1) ∧
      (∀ x ∈ c.2.2.2.2, ∃ a ∈ A, x = a.1.2) ∧ c.1.length = A.length ∧ c.2.1.length = A.length ∧
      c.2.2.1.length = P.flatten.length ∧ c.2.2.2.1.length = P.flatten.length ∧
      c.2.2.2.2.length = P.flatten.length := by
  obtain ⟨⟨r, hr⟩, hs, ht, hpred, hsucc⟩ := hdag
  obtain ⟨w, hfd⟩ := hw
  rw [isFlowDecomposition_iff] at hfd
  obtain ⟨hwalk, hwpos, hflow⟩ := hfd
  set ws := List.ofFn w with hwsdef
  have hws : ws.length = P.length := by simp [ws]
  have hwalkN : ∀ l ∈ P, IsArcWalk (tailN A) (headN A) s t l := by
    intro l hl
    obtain ⟨j, rfl⟩ := List.get_of_mem hl
    rw [← hp j, isArcWalk_map, tailN_comp_val, headN_comp_val]
    exact hwalk j
  have hwspos : ∀ x ∈ ws, 0 < x := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact hwpos j
  obtain ⟨hwk, hsum⟩ := paths_complete P ws hws hwspos hwalkN
  have hmemP : ∀ a ∈ P.flatten, a < A.length := by
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
    obtain ⟨j, rfl⟩ := List.get_of_mem hl
    rw [← hp j] at hal
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hal
    exact e.2
  set ρ := A.map fun a => compress r A a.1.1 with hρdef
  set ρh := A.map fun a => compress r A a.1.2 with hρhdef
  have hρlen : ρ.length = A.length := by simp [ρ]
  have hρhlen : ρh.length = A.length := by simp [ρh]
  have hWlen := length_blockW ws P hws
  have hUlen := length_flatten_map_eq P (tailN A)
  have hVlen := length_flatten_map_eq P (headN A)
  set L := arcRecs A ρ ρh with hL
  set E := entRecs (flat P) (blockW ws P) (P.flatten.map (tailN A)) (P.flatten.map (headN A))
    with hE
  have hrec : ∀ b ∈ L, ∃ e : Fin A.length,
      b = ⟨arcTail A e, arcHead A e, arcFlow A e, compress r A (arcTail A e),
        compress r A (arcHead A e)⟩ := by
    intro b hb
    obtain ⟨e, rfl⟩ := exists_of_mem_arcRecs hρlen hρhlen hb
    exact ⟨e, by simp [ρ, ρh, arcTail, arcHead]⟩
  have hmemL : ∀ e : Fin A.length,
      (⟨arcTail A e, arcHead A e, arcFlow A e, compress r A (arcTail A e),
        compress r A (arcHead A e)⟩ : ARec) ∈ L := by
    intro e
    have := arcRecs_getElem_mem hρlen hρhlen e
    simpa [ρ, ρh, arcTail, arcHead] using this
  have hrankmem : ∀ e : Fin A.length, r (arcTail A e) ∈ rankSet r A := by
    intro e
    exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map.2 ⟨A.get e,
      List.get_mem _ _, rfl⟩))
  have harcs : L.all (arcOk s t L) = true := by
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨e, rfl⟩ := hrec b hb
    simp only [arcOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨compress_lt (hrankmem e) (hr e), hs e⟩, ht e⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases he : arcTail A e = s
      · exact Or.inl he
      · obtain ⟨e', he'⟩ := hpred e he
        exact Or.inr ⟨_, hmemL e', he'⟩
    · by_cases he : arcHead A e = t
      · exact Or.inl he
      · obtain ⟨e', he'⟩ := hsucc e he
        exact Or.inr ⟨_, hmemL e', he'⟩
    · intro b' hb'
      obtain ⟨e', rfl⟩ := hrec b' hb'
      simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      refine ⟨?_, ?_⟩
      · by_cases h : arcTail A e = arcTail A e'
        · exact Or.inr (by rw [h])
        · exact Or.inl h
      · by_cases h : arcHead A e = arcTail A e'
        · exact Or.inr (by rw [h])
        · exact Or.inl h
  have hcons : ∀ o ∈ E, o.u = tailN A o.pos ∧ o.v = headN A o.pos :=
    fun o ho => cons_of_mem_entRecs_flat hWlen ho
  have hposE : ∀ o ∈ E, o.pos < A.length := by
    intro o ho
    apply hmemP
    rw [← map_fst_flat, ← map_pos_entRecs hWlen hUlen hVlen]
    exact List.mem_map_of_mem ho
  have hflows : flowsOk E 0 L = true := by
    rw [flowsOk_iff]
    intro i hi
    have hiA : i < A.length := by rwa [length_arcRecs hρlen hρhlen] at hi
    rw [getElem_arcRecs i hiA (by rwa [hρlen]) (by rwa [hρhlen]) hi]
    simp only [Nat.zero_add, flowAt, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨fun o ho => ?_, ?_⟩
    · by_cases hoi : o.pos = i
      · refine Or.inr ?_
        rw [(hcons o ho).1, (hcons o ho).2, hoi]
        simp only [tailN, headN, List.getD_eq_getElem _ _ hiA, and_self]
      · exact Or.inl hoi
    · rw [hsum i, sum_zipWith_eq _ P.length ws P hws rfl]
      have := hflow ⟨i, hiA⟩
      simp only [arcFlow] at this
      rw [List.get_eq_getElem] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ws, List.getElem_ofFn]
      congr 1
      rw [← List.count_map_of_injective _ _ Fin.val_injective, hp]
      rfl
  have hempty : (!(P.any List.isEmpty) || s == t) = true := by
    by_cases h : P.any List.isEmpty = true
    · obtain ⟨l, hl, hle⟩ := List.any_eq_true.1 h
      have := (hwalkN l hl).1 (List.isEmpty_iff.1 hle)
      simp [this]
    · simp [h]
  refine ⟨certOf r A P ws, ?_, ?_, ?_, ?_, ?_, ?_, hρlen, hρhlen, ?_, ?_, ?_⟩
  · have hposAll : E.all (fun o => decide (o.pos < A.length)) = true :=
      List.all_eq_true.2 fun o ho => decide_eq_true (hposE o ho)
    simp only [ok, certOf, ← hρdef, ← hρhdef, ← hL, ← hE, hρlen, hρhlen, hWlen, hUlen, hVlen,
      harcs, hflows, hwk, hempty, hposAll, beq_self_eq_true, Bool.and_self]
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact compress_le r A _
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact compress_le r A _
  · intro x hx
    obtain ⟨i, hi, hiw, hne, rfl⟩ := mem_blockW ws P x hx
    obtain ⟨a₀, l', hl'⟩ := List.exists_cons_of_ne_nil hne
    have ha₀ : a₀ ∈ (p ⟨i, hi⟩).map Fin.val := by
      rw [hp]; simp [hl']
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha₀
    refine ⟨A.get e, List.get_mem _ _, ?_⟩
    have hfe := hflow e
    have hle : w ⟨i, hi⟩ * (p ⟨i, hi⟩).count e ≤ ∑ j, w j * (p j).count e :=
      Finset.single_le_sum (f := fun j => w j * (p j).count e) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have hc : 1 ≤ (p ⟨i, hi⟩).count e := List.count_pos_iff.2 he
    simp only [ws, List.getElem_ofFn]
    calc w ⟨i, hi⟩ ≤ w ⟨i, hi⟩ * (p ⟨i, hi⟩).count e := Nat.le_mul_of_pos_right _ hc
      _ ≤ ∑ j, w j * (p j).count e := hle
      _ = (A.get e).2 := hfe.symm
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have haA := hmemP a ha
    exact ⟨A[a], List.getElem_mem haA, by simp only [tailN, List.getD_eq_getElem _ _ haA]⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have haA := hmemP a ha
    exact ⟨A[a], List.getElem_mem haA, by simp only [headN, List.getD_eq_getElem _ _ haA]⟩
  · simp only [certOf]; rw [hWlen, ← map_fst_flat, List.length_map]
  · simp only [certOf, List.length_map]
  · simp only [certOf, List.length_map]

/-! ## Sizes of decoded data -/

theorem eq_flatten_of_undelimitBlocksAux :
    ∀ (fuel : ℕ) (x : List Bool) (bs : List (List Bool)),
      undelimitBlocksAux fuel x = some bs → x = (bs.map delimit).flatten
  | fuel, [], bs, h => by
      cases fuel <;> simp only [undelimitBlocksAux, Option.some_inj] at h <;> subst h <;> rfl
  | 0, _ :: _, bs, h => by simp [undelimitBlocksAux] at h
  | fuel + 1, b :: x, bs, h => by
      simp only [undelimitBlocksAux] at h
      cases hu : undelimit (b :: x) with
      | none => simp [hu] at h
      | some pr =>
        obtain ⟨q, r⟩ := pr
        cases hr : undelimitBlocksAux fuel r with
        | none => simp [hu, hr] at h
        | some bs' =>
          simp only [hu, hr, Option.bind_some, Option.map_some, Option.some_inj] at h
          subst h
          rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu,
            eq_flatten_of_undelimitBlocksAux fuel r bs' hr]
          simp

theorem forall₂_of_mapM {α : Type} [MetaMathlibExt.BitstringEncoding α] :
    ∀ (bs : List (List Bool)) (as : List α), bs.mapM bitDecode = some as →
      List.Forall₂ (fun b a => bitDecode b = some a) bs as
  | [], as, h => by
      obtain rfl : [] = as := by simpa using h
      exact List.Forall₂.nil
  | b :: bs, as, h => by
      rw [List.mapM_cons] at h
      cases hb : bitDecode (α := α) b with
      | none => simp [hb] at h
      | some a =>
        cases hbs : bs.mapM (bitDecode (α := α)) with
        | none => simp [hb, hbs] at h
        | some as' =>
          simp only [hb, hbs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some_inj] at h
          subst h
          exact List.Forall₂.cons hb (forall₂_of_mapM bs as' hbs)

theorem decoded_list_parts {α : Type} [MetaMathlibExt.BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = _ at h
  cases hb : undelimitBlocks x with
  | none => simp [hb] at h
  | some bs =>
    simp only [hb, Option.bind_some] at h
    exact ⟨bs, eq_flatten_of_undelimitBlocksAux _ _ _ hb, forall₂_of_mapM bs as h⟩

theorem size_le_of_decode {q : List Bool} {n : ℕ} (h : bitDecode q = some n) :
    n.size ≤ q.length + 1 := by
  change some (Computability.decodeNat q) = some n at h
  rw [Option.some_inj] at h
  subst h
  rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le q

theorem length_le_of_forall₂ {α : Type} [MetaMathlibExt.BitstringEncoding α] {x : List Bool}
    {as : List (List α)} (h : bitDecode x = some as) : (as.map List.length).sum ≤ x.length := by
  obtain ⟨bs, rfl, h₂⟩ := decoded_list_parts h
  clear h
  induction h₂ with
  | nil => simp
  | cons hb _ ih =>
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      length_delimit]
    omega

theorem mem_of_forall₂ {α : Type} [MetaMathlibExt.BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) {a : α} (ha : a ∈ as) :
    ∃ q : List Bool, q.length ≤ x.length ∧ bitDecode q = some a := by
  obtain ⟨bs, rfl, h₂⟩ := decoded_list_parts h
  clear h
  induction h₂ with
  | nil => simp at ha
  | @cons b a' bs as' hb _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, by simp [length_delimit]; omega, hb⟩
    · obtain ⟨q, hq, hq'⟩ := ih ha
      exact ⟨q, by simp only [List.map_cons, List.flatten_cons, List.length_append] at hq ⊢; omega,
        hq'⟩

/- **Decoded instances are bounded by their input.** An input that decodes to `((s, t, A), P)`
has at least as many bits as arcs and as path entries, and every tail, head and flow has at most
one more binary digit than the input has bits. -/
theorem decode_bounds {x : List Bool} {s t : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {P : List (List ℕ)}
    (h : bitDecode (α := NetworkCode × List (List ℕ)) x = some ((s, t, A), P)) :
    A.length ≤ x.length ∧ P.flatten.length ≤ x.length ∧
      ∀ a ∈ A, a.1.1.size ≤ x.length + 1 ∧ a.1.2.size ≤ x.length + 1 ∧
        a.2.size ≤ x.length + 1 := by
  open Cslib.Complexity.PolynomialEncoding in
  obtain ⟨p₁, r₁, rfl, h₁, h₂⟩ := decoded_pair_parts h
  obtain ⟨ps, r₂, rfl, -, h₃⟩ := decoded_pair_parts h₁
  obtain ⟨pt, pA, rfl, -, h₄⟩ := decoded_pair_parts h₃
  have hpA : pA.length ≤ (delimit (delimit ps ++ (delimit pt ++ pA)) ++ r₁).length := by
    simp only [List.length_append, length_delimit]; omega
  have hr₁ : r₁.length ≤ (delimit (delimit ps ++ (delimit pt ++ pA)) ++ r₁).length := by
    simp
  refine ⟨(decoded_list_length_le h₄).trans hpA, ?_, fun a ha => ?_⟩
  · rw [List.length_flatten]
    exact (length_le_of_forall₂ h₂).trans hr₁
  · obtain ⟨q, hq, hq'⟩ := mem_of_forall₂ h₄ ha
    obtain ⟨q₁, qc, rfl, hq₁, hqc⟩ := decoded_pair_parts (a := a.1) (b := a.2) hq'
    obtain ⟨qu, qv, rfl, hqu, hqv⟩ := decoded_pair_parts (a := a.1.1) (b := a.1.2) hq₁
    have h₁ := size_le_of_decode hqu
    have h₂ := size_le_of_decode hqv
    have h₃ := size_le_of_decode hqc
    simp only [List.length_append, length_delimit] at hq h₁ h₂ h₃
    refine ⟨?_, ?_, ?_⟩ <;> omega

/- The certificate encoding is quadratic in a common bound `m` on the list lengths and the
binary sizes of the entries. -/
theorem length_bitEncode_cert_le {c : Cert} {m : ℕ} (h₁ : c.1.length ≤ m) (h₂ : c.2.1.length ≤ m)
    (h₃ : c.2.2.1.length ≤ m) (h₄ : c.2.2.2.1.length ≤ m) (h₅ : c.2.2.2.2.length ≤ m)
    (s₁ : ∀ x ∈ c.1, x.size ≤ m + 1) (s₂ : ∀ x ∈ c.2.1, x.size ≤ m + 1)
    (s₃ : ∀ x ∈ c.2.2.1, x.size ≤ m + 1) (s₄ : ∀ x ∈ c.2.2.2.1, x.size ≤ m + 1)
    (s₅ : ∀ x ∈ c.2.2.2.2, x.size ≤ m + 1) :
    (bitEncode c).length ≤ 30 * (m + 1) ^ 2 := by
  open Cslib.Complexity.PolynomialEncoding in
  have e₁ := list_nat_encode_length_le c.1 (m + 1) s₁
  have e₂ := list_nat_encode_length_le c.2.1 (m + 1) s₂
  have e₃ := list_nat_encode_length_le c.2.2.1 (m + 1) s₃
  have e₄ := list_nat_encode_length_le c.2.2.2.1 (m + 1) s₄
  have e₅ := list_nat_encode_length_le c.2.2.2.2 (m + 1) s₅
  change (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++ (delimit (bitEncode c.2.2.1) ++
    (delimit (bitEncode c.2.2.2.1) ++ bitEncode c.2.2.2.2)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have k₁ := Nat.mul_le_mul_right (2 * (m + 1) + 1) h₁
  have k₂ := Nat.mul_le_mul_right (2 * (m + 1) + 1) h₂
  have k₃ := Nat.mul_le_mul_right (2 * (m + 1) + 1) h₃
  have k₄ := Nat.mul_le_mul_right (2 * (m + 1) + 1) h₄
  have k₅ := Nat.mul_le_mul_right (2 * (m + 1) + 1) h₅
  nlinarith

theorem size_le_of_le {a b m : ℕ} (h : a ≤ b) (hb : b.size ≤ m) : a.size ≤ m :=
  (Nat.size_le_size h).trans hb

/- The bound on witness lengths: `30 (n + 1) ^ 2` for inputs of length `n`. -/
noncomputable def witnessBound : Polynomial ℕ := Polynomial.C 30 * (Polynomial.X + 1) ^ 2

/-- **k-Flow Weight Assignment by certificates.** The k-Flow Weight Assignment problem `kfwaDec`
accepts a bit string `x` exactly when some bit string `w` of length at most `30 (|x| + 1) ^ 2`
passes `kfwaCheck x w`.

Source: derived here. K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and
transcript assembly*, arXiv:1706.07851 (2017), Theorem 16, states that k-Flow Weight Assignment is
NP-complete; its proof shows only the hardness. -/
theorem kfwaDec_iff (x : List Bool) :
    kfwaDec x = true ↔
      ∃ w : List Bool, w.length ≤ witnessBound.eval x.length ∧ kfwaCheck x w = true := by
  unfold kfwaDec kfwaCheck
  cases hx : bitDecode (α := NetworkCode × List (List ℕ)) x with
  | none => simp
  | some inst =>
    obtain ⟨⟨s, t, A⟩, P⟩ := inst
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hdag, p, hp, hw⟩
      obtain ⟨c, hok, hρ, hρh, hW, hU, hV, l₁, l₁', l₂, l₃, l₄⟩ := ok_complete hdag hp hw
      obtain ⟨hA, hP, hsz⟩ := decode_bounds hx
      refine ⟨bitEncode c, ?_, by rw [bitDecode_bitEncode]; exact hok⟩
      simp only [witnessBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hrank : ∀ r, r ≤ 2 * A.length → r.size ≤ x.length + 1 := by
        intro r hr'
        rw [Nat.size_le]
        calc r ≤ 2 * x.length := by omega
          _ < 2 * 2 ^ x.length := by have := Nat.lt_two_pow_self (n := x.length); omega
          _ = 2 ^ (x.length + 1) := by ring
      refine length_bitEncode_cert_le (m := x.length) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun r hr => hrank r (hρ r hr)) (fun r hr => hrank r (hρh r hr))
        (fun w hw' => ?_) (fun u hu => ?_) (fun v hv => ?_)
      · obtain ⟨a, ha, hwa⟩ := hW w hw'
        exact size_le_of_le hwa (hsz a ha).2.2
      · obtain ⟨a, ha, rfl⟩ := hU u hu
        exact (hsz a ha).1
      · obtain ⟨a, ha, rfl⟩ := hV v hv
        exact (hsz a ha).2.1
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [hc] at hw
      | some c =>
        simp only [hc] at hw
        exact ok_sound hw

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment
