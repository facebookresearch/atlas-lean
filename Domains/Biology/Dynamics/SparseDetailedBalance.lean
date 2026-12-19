/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.BalancedRealizationLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition as a sparse detailed-balance problem

Place `n` distinct one-species complexes at exponents `0,…,n-1`, and two receiving complexes
at `n,n+1`. At concentration one, detailed balance means that the two directions on each
edge have the same rate. Demand coefficients `2aᵢ` at the first `n` complexes, and minus
the total supply `∑ aᵢ` at each receiver. A partition routes each supply to one receiver.
Conversely, `n` reversible pairs cannot connect `n+2` vertices. The coefficient sum on
each component is zero, forcing the two receivers into distinct components.

Sources: Sparse detailed balance is discussed by Szederkényi–Hangos, arXiv:1010.4477,
§4.1; the reduction below is derived here. PARTITION is problem SP12 in M. R. Garey and
D. S. Johnson, *Computers and Intractability* (1979).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.BalancedRealizationLP

open Finset

/-- The coefficients of a one-species system specified by reversible pairs with the same
rate `r e` in each direction. For a pair of exponents `Y(u),Y(v)`, its coefficients are
`r (Y(v)-Y(u))` at `u` and the negative of this quantity at `v`. Equal exponents, loops,
zero rates and repeated pairs are allowed. Equal forward and reverse rates balance at one.

Sources: Derived from Szederkényi–Hangos, §2.2, equations (3)–(7), and Definition 2.2. -/
noncomputable def pairCoefficients {V E : Type*} [DecidableEq V] [Fintype E] (Y : V → ℕ)
    (u v : E → V) (r : E → ℝ) (j : V) : ℝ :=
  ∑ e, ((if u e = j then ((Y (v e) : ℝ) - Y (u e)) * r e else 0) -
    (if v e = j then ((Y (v e) : ℝ) - Y (u e)) * r e else 0))

/-- The distinct one-species complex exponents: `i` for supplier `i`, `n` for the first
receiver, and `n+1` for the second.

Sources: Constructed here for the sparse-realization reduction. -/
def supplyExponents (n : ℕ) : Fin n ⊕ Bool → ℕ :=
  Sum.elim Fin.val (fun b => if b then n + 1 else n)

/-- The coefficient vector has `2 aᵢ` at each supplier and `-∑ aᵢ` at each receiver.

Sources: Constructed here for the sparse-realization reduction. -/
noncomputable def supplyDemand {n : ℕ} (a : Fin n → ℕ) : Fin n ⊕ Bool → ℝ :=
  Sum.elim (fun i => 2 * (a i : ℝ)) (fun _ => -(∑ i, (a i : ℝ)))

/-- The coefficient formula for reversible pairs really is realized on the indicated
complexes: summing the pair contributions gives a symmetric Kirchhoff matrix, with no
positive off-diagonal entries outside the listed pairs. Symmetry means detailed balance
at unit concentration, where every activity is one.

Sources: Derived from Szederkényi–Hangos, §2.2, equations (3)–(7), and §3.3, equation (34). -/
theorem pairCoefficients_realizes {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (Y : V → ℕ) (u v : E → V) (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    ∃ K : Matrix V V ℝ, Realizes (Matrix.of fun (_ : Unit) j => Y j)
        (Matrix.of fun (_ : Unit) j => pairCoefficients Y u v r j) K ∧ K.transpose = K ∧
      ∀ i j, i ≠ j → 0 < K i j → ∃ e, (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i) := by
  classical
  let d (e : E) (j : V) : ℝ := (if v e = j then 1 else 0) - (if u e = j then 1 else 0)
  let K := Matrix.of fun i j => ∑ e, d e i * (-d e j * r e)
  have moment (f : V → ℝ) (j : V) : (∑ i, f i * K i j) = ∑ e,
      ((if u e = j then (f (v e) - f (u e)) * r e else 0) -
       (if v e = j then (f (v e) - f (u e)) * r e else 0)) := by
    simp only [K, Matrix.of_apply, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    simp_rw [← mul_assoc, ← sum_mul]
    have hd : (∑ i, f i * d e i) = f (v e) - f (u e) := by
      simp [d, mul_sub, sum_sub_distrib, mul_ite]
    rw [hd]
    by_cases hu : u e = j <;> by_cases hv : v e = j <;> simp [d, hu, hv]
    ring
  refine ⟨K, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext s j
    exact moment (fun i => (Y i : ℝ)) j
  · intro j
    simpa using moment (fun _ => 1) j
  · intro i j hij
    apply sum_nonneg
    intro e _
    by_cases hi : v e = i <;> by_cases hj : v e = j <;>
      by_cases hi' : u e = i <;> by_cases hj' : u e = j <;> simp_all [d]
  · ext i j
    exact sum_congr rfl fun e _ => by ring
  · intro i j hij hp
    by_contra! hn
    have hzero : K i j = 0 := by
      apply sum_eq_zero
      intro e _
      have he := hn e
      by_cases hi : v e = i <;> by_cases hj : v e = j <;>
        by_cases hi' : u e = i <;> by_cases hj' : u e = j <;> simp_all [d]
    exact hp.ne' hzero

/-- Positive pairs oriented from the smaller to the larger one-species exponent. If `Y`
is injective and `K` symmetric, this counts each positive unordered off-diagonal pair once.

Sources: Derived here from the reversible pairs of Szederkényi–Hangos, §§2.4 and 4.1. -/
noncomputable def positivePairs {V : Type*} [Fintype V] (Y : V → ℕ) (K : Matrix V V ℝ) :
    Finset (V × V) := univ.filter fun p => Y p.1 < Y p.2 ∧ 0 < K p.1 p.2

/-- A one-species coefficient vector `M` admits a symmetric Kirchhoff realization on `Y`
with at most `n` positive pairs oriented by increasing exponent. For distinct exponents
these are its unordered reaction pairs; symmetry is detailed balance at concentration one.

Sources: Matrix formulation derived here from Szederkényi–Hangos, §§3.3 and 4.1. -/
def HasSparseMatrix {V : Type*} [Fintype V] (Y : V → ℕ) (M : V → ℝ) (n : ℕ) : Prop :=
  ∃ K : Matrix V V ℝ, Realizes (Matrix.of fun (_ : Unit) j => Y j)
    (Matrix.of fun (_ : Unit) j => M j) K ∧ K.transpose = K ∧ (positivePairs Y K).card ≤ n

private theorem sum_positivePairs {V : Type*} [Fintype V] [DecidableEq V]
    {Y : V → ℕ} (hY : Function.Injective Y) {M : V → ℝ} {K : Matrix V V ℝ}
    (hK : Realizes (Matrix.of fun (_ : Unit) j => Y j) (Matrix.of fun (_ : Unit) j => M j) K)
    (hs : K.transpose = K) :
    let P := positivePairs Y K
    pairCoefficients Y (fun p : P => p.1.1) (fun p => p.1.2) (fun p => K p.1.1 p.1.2) = M := by
  intro P
  let rate (p : V × V) := if p ∈ P then K p.1 p.2 else 0
  have symm (i j : V) : K j i = K i j := congrFun (congrFun hs i) j
  have both (i j : V) (hij : i ≠ j) : rate (j, i) + rate (i, j) = K i j := by
    by_cases hp : 0 < K i j
    · rcases lt_or_gt_of_ne (hY.ne hij) with h | h <;>
        simp [rate, P, positivePairs, symm i j, hp, h, h.not_gt]
    · have hz := le_antisymm (le_of_not_gt hp) (hK.2.2 i j hij)
      simp [rate, P, positivePairs, symm i j, hz]
  funext j
  let delta (p : V × V) := (Y p.2 : ℝ) - Y p.1
  let term (p : V × V) (a : ℝ) := (if p.1 = j then delta p * a else 0) -
    (if p.2 = j then delta p * a else 0)
  have src (f : V → V → ℝ) : (∑ p : V × V, if p.1 = j then f p.1 p.2 else 0) =
      ∑ i, f j i := by simp [Fintype.sum_prod_type_right]
  have dst (f : V → V → ℝ) : (∑ p : V × V, if p.2 = j then f p.1 p.2 else 0) =
      ∑ i, f i j := by simp [Fintype.sum_prod_type]
  calc
    _ = ∑ p ∈ P, term p (K p.1 p.2) := Finset.sum_coe_sort ..
    _ = ∑ p, term p (rate p) := by
      rw [← Fintype.sum_ite_mem P (fun p => term p (K p.1 p.2))]
      apply sum_congr rfl
      intro p _
      by_cases h : p ∈ P <;> simp [term, rate, h]
    _ = ∑ i, ((Y i : ℝ) - Y j) * K i j := by
      dsimp only [term]
      rw [sum_sub_distrib, src (fun u v => delta (u, v) * rate (u, v)),
        dst (fun u v => delta (u, v) * rate (u, v)), ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : i = j
      · simp [delta, h]
      · rw [← both i j h]
        dsimp [delta]
        ring
    _ = M j := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, hK.2.1, mul_zero, sub_zero]
      exact congrFun (congrFun hK.1 ()) j

/-- Read the positive unordered pairs of a symmetric realization on distinct one-species
complexes. If there are at most `n` pairs and the vertex set is nonempty, enumerate them
and pad to exactly `n` entries with zero rates; their pair coefficients are exactly `M`.

Sources: Converse derived here from Szederkényi–Hangos, §§2.2, 3.3 and 4.1. -/
theorem pairList_of_sparse_matrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Y : V → ℕ} (hY : Function.Injective Y) {M : V → ℝ} {K : Matrix V V ℝ} {n : ℕ}
    (hK : Realizes (Matrix.of fun (_ : Unit) j => Y j) (Matrix.of fun (_ : Unit) j => M j) K)
    (hs : K.transpose = K) (hn : (positivePairs Y K).card ≤ n) :
    ∃ (u v : Fin n → V) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) ∧ pairCoefficients Y u v r = M := by
  classical
  let P := positivePairs Y K
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  let e := P.equivFin.symm
  let dummy : V := Classical.ofNonempty
  let u (i : Fin (P.card + t)) : V := Fin.addCases (fun k => (e k).1.1) (fun _ => dummy) i
  let v (i : Fin (P.card + t)) : V := Fin.addCases (fun k => (e k).1.2) (fun _ => dummy) i
  let r (i : Fin (P.card + t)) : ℝ := Fin.addCases (fun k => K (e k).1.1 (e k).1.2)
    (fun _ => 0) i
  refine ⟨u, v, r, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · have hpos := (mem_filter.mp (e k).2).2.2
      simpa [r] using hpos.le
    · change 0 ≤ r (Fin.natAdd P.card k)
      simp [r]
  · rw [← sum_positivePairs hY hK hs]
    funext j
    let f (p : P) := (if p.1.1 = j then ((Y p.1.2 : ℝ) - Y p.1.1) * K p.1.1 p.1.2 else 0) -
      (if p.1.2 = j then ((Y p.1.2 : ℝ) - Y p.1.1) * K p.1.1 p.1.2 else 0)
    change (pairCoefficients Y u v r j) = ∑ p, f p
    rw [pairCoefficients, Fin.sum_univ_add]
    simpa [u, v, r, f] using e.sum_comp f

/-- For distinct one-species complexes and a nonempty vertex set, existence of a symmetric
Kirchhoff realization with at most `n` positive unordered pairs is equivalent to existence
of a padded list of `n` reversible pairs with the same coefficients and nonnegative rates.

Sources: Matrix/list equivalence derived here for Szederkényi–Hangos, §§3.3 and 4.1. -/
theorem hasSparseMatrix_iff_pairList {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Y : V → ℕ} (hY : Function.Injective Y) (M : V → ℝ) (n : ℕ) : HasSparseMatrix Y M n ↔
      ∃ (u v : Fin n → V) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) ∧ pairCoefficients Y u v r = M := by
  classical
  constructor
  · rintro ⟨K, hK, hs, hn⟩
    exact pairList_of_sparse_matrix hY hK hs hn
  · rintro ⟨u, v, r, hr, rfl⟩
    obtain ⟨K, hK, hs, hcover⟩ := pairCoefficients_realizes Y u v r hr
    let orient (e : Fin n) := if Y (u e) < Y (v e) then (u e, v e) else (v e, u e)
    refine ⟨K, hK, hs, (card_le_card (t := univ.image orient) ?_).trans ?_⟩
    · rintro ⟨i, j⟩ hp
      obtain ⟨hlt, hpos⟩ := (mem_filter.mp hp).2
      obtain ⟨e, he | he⟩ := hcover i j (fun h => hlt.ne (congrArg Y h)) hpos
      · exact mem_image.mpr ⟨e, mem_univ _, by simp [orient, he.1, he.2, hlt]⟩
      · exact mem_image.mpr ⟨e, mem_univ _, by simp [orient, he.1, he.2, hlt.not_gt]⟩
    · simpa using (card_image_le (s := univ) (f := orient))

/-- The supplier and receiver exponents are pairwise distinct, including when there are no
suppliers.

Sources: Derived here for the two-receiver construction. -/
theorem supplyExponents_injective (n : ℕ) : Function.Injective (supplyExponents n) := by
  rintro (i | b) (j | c) h
  · exact congrArg Sum.inl (Fin.ext h)
  · cases c <;> simp [supplyExponents] at h <;> omega
  · cases b <;> simp [supplyExponents] at h <;> omega
  · cases b <;> cases c <;> simp_all [supplyExponents]

private theorem cut_sum {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (Y : V → ℕ) (u v : E → V) (r : E → ℝ) (P : V → Prop) [DecidablePred P]
    (hP : ∀ e, P (u e) ↔ P (v e)) : (∑ j, if P j then pairCoefficients Y u v r j else 0) = 0 := by
  let w (e : E) := ((Y (v e) : ℝ) - Y (u e)) * r e
  have term (j : V) : (if P j then pairCoefficients Y u v r j else 0) =
      ∑ e, ((if u e = j then (if P (u e) then w e else 0) else 0) -
        (if v e = j then (if P (v e) then w e else 0) else 0)) := by
    split_ifs with h
    · apply sum_congr rfl
      intro e _
      by_cases hu : u e = j <;> by_cases hv : v e = j <;> simp [w, hu, hv, h]
    · symm
      apply sum_eq_zero
      intro e _
      by_cases hu : u e = j <;> by_cases hv : v e = j <;> simp [hu, hv, h]
  simp_rw [term]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  simp [sum_sub_distrib, hP e]

/-- Positive integer loads have an equal-sum partition exactly when the specified
one-species system admits at most `n` reversible pairs detailed balanced at concentration
one. The list of pairs has length `n`: a zero rate pads a shorter list, and repetitions
do not add new edges. The family uses `n+2` complexes, integer exponents at most `n+1`,
and the coefficients `2aᵢ` and `-∑aᵢ`.

Sources: Reduction derived here for the sparse case of Szederkényi–Hangos, §4.1;
Garey–Johnson, *Computers and Intractability*, SP12 (PARTITION). -/
theorem partition_iff_sparse_detailed {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    (∃ s : Finset (Fin n), 2 * (∑ i ∈ s, a i) = ∑ i, a i) ↔
      ∃ (u v : Fin n → Fin n ⊕ Bool) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) ∧
        pairCoefficients (supplyExponents n) u v r = supplyDemand a := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    let u : Fin n → Fin n ⊕ Bool := Sum.inl
    let v : Fin n → Fin n ⊕ Bool := fun i => .inr (decide (i ∈ s))
    let d (i : Fin n) := (supplyExponents n (v i) : ℝ) - supplyExponents n (u i)
    have hd (i : Fin n) : 0 < d i := by
      have h : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      by_cases hi : i ∈ s <;> simp [d, v, u, supplyExponents, hi]
      linarith
    let r (i : Fin n) := 2 * (a i : ℝ) / d i
    have hw (i : Fin n) : ((supplyExponents n (v i) : ℝ) - supplyExponents n (u i)) * r i =
        2 * a i := by change d i * (_ / d i) = _; field_simp [(hd i).ne']
    have hT : (∑ i ∈ s, (2 : ℝ) * a i) = ∑ i, (a i : ℝ) := by
      rw [← mul_sum]; exact_mod_cast hs
    have hF : (∑ i ∈ univ \ s, (2 : ℝ) * a i) = ∑ i, (a i : ℝ) := by
      have he := sum_sdiff (f := fun i => (2 : ℝ) * a i) (subset_univ s)
      rw [hT, show (∑ i, (2 : ℝ) * a i) = 2 * ∑ i, (a i : ℝ) from (mul_sum ..).symm] at he
      linarith
    refine ⟨u, v, r, fun i => div_nonneg (by positivity) (hd i).le, ?_⟩
    funext j
    rw [pairCoefficients]
    simp_rw [hw]
    rcases j with i | b
    · simp [u, v, supplyDemand]
    · cases b
      · have h' : (∑ i, if i ∈ s then (0 : ℝ) else 2 * a i) = ∑ i, (a i : ℝ) := by
          convert hF using 1
          rw [← filter_notMem_eq_sdiff, sum_filter]
          exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
        simpa [u, v, supplyDemand, sum_neg_distrib] using h'
      · simpa [u, v, supplyDemand, sum_neg_distrib, ← sum_filter] using congrArg Neg.neg hT
  · rintro ⟨u, v, r, _, hM⟩
    let E := univ.image (fun i => Sym2.mk (u i) (v i))
    let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n ⊕ Bool)))
    have hsmall : Nat.card G.edgeSet ≤ n := by
      calc
        _ = G.edgeSet.ncard := Nat.card_coe_set_eq _
        _ ≤ (E : Set _).ncard := Set.ncard_le_ncard (by
          change (SimpleGraph.fromEdgeSet _).edgeSet ⊆ _
          rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset)
        _ = E.card := Set.ncard_coe_finset _
        _ ≤ n := by simpa [E] using (card_image_le (f := fun i => Sym2.mk (u i) (v i))
          (s := (univ : Finset (Fin n))))
    have hdisc : ¬G.Connected := by
      intro hc
      have h := hc.card_vert_le_card_edgeSet_add_one
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_bool] at h ⊢
      rw [Nat.card_eq_fintype_card] at hsmall
      omega
    have hreach (e : Fin n) : G.Reachable (u e) (v e) := by
      by_cases he : u e = v e
      · rw [he]
      · apply SimpleGraph.Adj.reachable
        exact ⟨mem_image.mpr ⟨e, mem_univ _, rfl⟩, he⟩
    have cut (j : Fin n ⊕ Bool) :
        (∑ i : Fin n, if G.Reachable j (.inl i) then 2 * (a i : ℝ) else 0) +
        ((if G.Reachable j (.inr true) then -(∑ i, (a i : ℝ)) else 0) +
         (if G.Reachable j (.inr false) then -(∑ i, (a i : ℝ)) else 0)) = 0 := by
      have h := cut_sum (supplyExponents n) u v r (G.Reachable j) fun e =>
        ⟨fun hu => hu.trans (hreach e), fun hv => hv.trans (hreach e).symm⟩
      rw [hM] at h
      simpa only [Fintype.sum_sum_type, Fintype.sum_bool, supplyDemand, Sum.elim_inl,
        Sum.elim_inr] using h
    have hsep : ¬G.Reachable (.inr true) (.inr false) := by
      intro hs
      apply hdisc
      -- If the sinks meet, no nonempty component can be disjoint from both sinks:
      -- a supplier in such a component would give a strictly positive coefficient sum.
      apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).2
      refine ⟨.inr true, fun j => ?_⟩
      rcases j with i | b
      · by_contra hno
        have h1 : ¬G.Reachable (.inl i) (.inr true) := fun h => hno h.symm
        have h2 : ¬G.Reachable (.inl i) (.inr false) := fun h => h1 (h.trans hs.symm)
        have hz := cut (.inl i)
        simp only [ite_eq_right h1, ite_eq_right h2, add_zero] at hz
        have hp : 0 < ∑ k : Fin n, if G.Reachable (.inl i) (.inl k) then 2 * (a k : ℝ) else 0 :=
          (sum_pos_iff_of_nonneg (fun k _ => by split <;> positivity)).mpr
            ⟨i, mem_univ _, by simp [ha i]⟩
        exact hp.ne' hz
      · cases b <;> simp [hs]
    let s := univ.filter fun i : Fin n => G.Reachable (.inr true) (.inl i)
    have h := cut (.inr true)
    simp only [SimpleGraph.Reachable.rfl, ite_true, ite_eq_right hsep, add_zero] at h
    refine ⟨s, ?_⟩
    have he : (∑ i ∈ s, (2 : ℝ) * a i) = ∑ i, (a i : ℝ) := by
      rw [show s = _ from rfl, sum_filter]
      linarith
    rw [← mul_sum] at he
    exact_mod_cast he

/-- Binary PARTITION on positive loads is equivalent to existence of a symmetric Kirchhoff
matrix for the two-receiver instance with at most `n` positive unordered pairs. The budget
is on the matrix itself, not on an assumed parametrization of it.

Sources: Derived here for the sparse detailed-balance case of Szederkényi–Hangos, §4.1. -/
theorem partition_iff_sparse_matrix {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    (∃ s : Finset (Fin n), 2 * (∑ i ∈ s, a i) = ∑ i, a i) ↔
      HasSparseMatrix (supplyExponents n) (supplyDemand a) n :=
  (partition_iff_sparse_detailed a ha).trans
    (hasSparseMatrix_iff_pairList (supplyExponents_injective n) _ n).symm

end Domains.Biology.Dynamics.BalancedRealizationLP
