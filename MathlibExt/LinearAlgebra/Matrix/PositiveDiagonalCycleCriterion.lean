/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetrizable
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import all Mathlib.LinearAlgebra.Matrix.Symmetrizable
import Mathlib.Analysis.Real.Sqrt

/-!
# Positive diagonal symmetrization and the cycle criterion

Under sign symmetry the ratio of opposite entries on each support edge is positive. A simple
cycle condition forces the product of ratios around every closed walk to be one. Choosing a
root in each component and multiplying ratios along paths constructs symmetrizing weights.
Changing the value at a root rescales the weights on exactly that component.
-/

open SimpleGraph Matrix

namespace Matrix

variable {ι : Type*}

/-- **Undirected support for diagonal symmetrization.** Distinct indices $i,j$ are adjacent
when both $a_{ij}$ and $a_{ji}$ are nonzero. Under sign symmetry, either direction alone
detects the edge. A one-sided zero is excluded separately by the sign requirement.

Source: The off-diagonal support graph used here is based on J. McKee and C. Smyth,
*Symmetrizable integer matrices having all their eigenvalues in the interval $[-2,2]$*,
Algebraic Combinatorics 3 (2020), no. 3, 775–789, [DOI](https://doi.org/10.5802/alco.113),
Definitions 4.1 and 4.3 and Proposition 4.15, pp. 781, 783. -/
@[expose] public def symmetrizerSupport (A : Matrix ι ι ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev SignOK (A : Matrix ι ι ℝ) := ∀ i j, i ≠ j →
  (A i j = 0 ∧ A j i = 0) ∨ 0 < A i j * A j i

private noncomputable def prodW {G : SimpleGraph ι} (f : ι → ι → ℝ) {i j : ι}
    (p : G.Walk i j) : ℝ := (p.darts.map (fun e => f e.fst e.snd)).prod

/-- **Balanced products on simple support cycles.** On every simple cycle of the loopless
support graph, multiply the matrix entries in traversal order and compare with traversal in
reverse. Here `Walk.IsCycle` means a nonempty closed trail with no repeated vertex except its
initial and final one; in a simple graph its length is at least three.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), Definition 4.13, (7), p. 783. Their definition tests
arbitrary cyclic index sequences; this predicate tests only simple cycles of the support. -/
@[expose] public def HasBalancedSimpleCycles (A : Matrix ι ι ℝ) : Prop :=
  ∀ i (p : A.symmetrizerSupport.Walk i i), p.IsCycle →
    (p.darts.map (fun e => A e.fst e.snd)).prod =
      (p.reverse.darts.map (fun e => A e.fst e.snd)).prod

end Matrix

namespace Matrix

variable {ι : Type*}

variable {G : SimpleGraph ι} {f : ι → ι → ℝ}

private lemma prodW_nil (i : ι) : prodW f (.nil : G.Walk i i) = 1 := by
  simp [prodW]

private lemma prodW_cons {i j k : ι} (h : G.Adj i j) (p : G.Walk j k) :
    prodW f (.cons h p) = f i j * prodW f p := by
  simp [prodW]

private lemma prodW_append {i j k : ι} (p : G.Walk i j) (q : G.Walk j k) :
    prodW f (p.append q) = prodW f p * prodW f q := by
  simp [prodW, Walk.darts_append]

private lemma prodW_pos (hpos : ∀ {i j}, G.Adj i j → 0 < f i j)
    {i j : ι} (p : G.Walk i j) : 0 < prodW f p := by
  induction p with
  | nil => rw [prodW_nil]; exact zero_lt_one
  | cons h p ih => rw [prodW_cons]; exact mul_pos (hpos h) ih

/-- Close both walks by the same return walk and cancel its positive product. -/
private lemma prodW_eq_of_return (hpos : ∀ {i j}, G.Adj i j → 0 < f i j)
    (hclosed : ∀ i (p : G.Walk i i), prodW f p = 1)
    {i j : ι} (p q : G.Walk i j) (r : G.Walk j i) : prodW f p = prodW f q := by
  apply mul_right_cancel₀ (prodW_pos hpos r).ne'
  simpa only [prodW_append] using (hclosed i (p.append r)).trans (hclosed i (q.append r)).symm

/-- Positive edge weights with product one on every closed walk admit a positive potential. -/
private theorem exists_pos_potential_of_closed_walks
    (hpos : ∀ {i j}, G.Adj i j → 0 < f i j)
    (hclosed : ∀ i (p : G.Walk i i), prodW f p = 1) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ {i j}, G.Adj i j → w j = w i * f i j := by
  classical
  let root : G.ConnectedComponent → ι := @Quotient.out _ G.reachableSetoid
  have reachable (i : ι) : G.Reachable (root (G.connectedComponentMk i)) i :=
    ConnectedComponent.exact (Quotient.out_eq (s := G.reachableSetoid) (G.connectedComponentMk i))
  let path (i : ι) : G.Walk (root (G.connectedComponentMk i)) i := (reachable i).some
  refine ⟨fun i => prodW f (path i), fun i => prodW_pos hpos (path i), ?_⟩
  intro i j hij
  -- The chosen walk to j and the walk to i followed by ij start at the same root.
  have compare {a b : ι} (hab : a = b) (p : G.Walk a j) (q : G.Walk b j) :
      prodW f p = prodW f q := by
    subst b
    exact prodW_eq_of_return hpos hclosed p q p.reverse
  calc
    prodW f (path j) = prodW f ((path i).append hij.toWalk) :=
      compare (congrArg root (ConnectedComponent.sound hij.reachable).symm) _ _
    _ = prodW f (path i) * f i j := by
      rw [prodW_append, Adj.toWalk, prodW_cons, prodW_nil, mul_one]

end Matrix

namespace Matrix

variable {ι : Type*}

/-- Reciprocal edge weights with unit product on simple cycles have unit product on closed walks. -/
private theorem prodW_closed_eq_one {G : SimpleGraph ι} (f : ι → ι → ℝ)
    (hr : ∀ {i j}, G.Adj i j → f i j * f j i = 1)
    (hc : ∀ i (p : G.Walk i i), p.IsCycle → prodW f p = 1) :
    ∀ i (p : G.Walk i i), prodW f p = 1 := by
  -- A single edge followed by a simple return path is a cycle or a backtrack.
  have hreturn {a b : ι} (h : G.Adj a b) (t : G.Walk b a) (ht : t.IsPath) :
      f a b * prodW f t = 1 := by
    by_cases hn : 3 ≤ (Walk.cons h t).length
    · exact hc a _ (Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy] using ht, hn⟩)
    · have hshort : t.length ≤ 1 := by simp only [Walk.length_cons] at hn; omega
      rw [Walk.eq_of_length_le_one (q := h.symm.toWalk) hshort (by simp)]
      simpa [Adj.toWalk, prodW_cons, prodW] using hr h
  -- Erase loops from the tail first, maintaining both endpoints and the product.
  have reduce {a b : ι} (p : G.Walk a b) :
      ∃ s : G.Walk a b, s.IsPath ∧ prodW f p = prodW f s := by
    induction p with
    | nil => exact ⟨.nil, Walk.IsPath.nil, rfl⟩
    | @cons a b c h p ih =>
      obtain ⟨q, hq, hpq⟩ := ih
      by_cases ha : a ∈ q.support
      · obtain ⟨t, s, ht, hs, rfl⟩ := hq.mem_support_iff_exists_append.mp ha
        refine ⟨s, hs, ?_⟩
        rw [prodW_cons, hpq, prodW_append, ← mul_assoc, hreturn h t ht, one_mul]
      · exact ⟨.cons h q, hq.cons ha, by rw [prodW_cons, prodW_cons, hpq]⟩
  intro i p
  obtain ⟨s, hs, hps⟩ := reduce p
  rw [hps, (Walk.isPath_iff_nil.mp hs).eq_nil]
  rfl

end Matrix

namespace Matrix

variable {ι : Type*} {A : Matrix ι ι ℝ} {i j : ι}

/-- The ratio of the forward matrix entry to its reverse. -/
private noncomputable def r (A : Matrix ι ι ℝ) (i j : ι) : ℝ := A i j / A j i

private lemma r_pos (hs : SignOK A) (h : (symmetrizerSupport A).Adj i j) : 0 < r A i j := by
  rcases hs i j h.1 with hz | hp
  · exact (h.2.1 hz.1).elim
  · exact div_pos_iff.mpr (mul_pos_iff.mp hp)

private lemma r_mul_reverse (h : (symmetrizerSupport A).Adj i j) : r A i j * r A j i = 1 := by
  unfold r
  rw [div_mul_div_comm, mul_comm (A j i) (A i j), div_self (mul_ne_zero h.2.1 h.2.2)]

private lemma prodW_ne_zero (p : (symmetrizerSupport A).Walk i j) : prodW A p ≠ 0 := by
  induction p with
  | nil => exact one_ne_zero
  | cons h _ ih => exact mul_ne_zero h.2.1 ih

private lemma prodW_r_eq_div {G : SimpleGraph ι} (p : G.Walk i j) :
    prodW (r A) p = prodW A p / prodW A p.reverse := by
  simp only [prodW, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.prod_reverse,
    List.map_map]
  exact Multiset.prod_map_div (m := (p.darts : Multiset G.Dart))
    (f := fun e => A e.fst e.snd) (g := fun e => A e.snd e.fst)

private lemma prodW_r_eq_one_of_isCycle (hb : HasBalancedSimpleCycles A)
    (p : (symmetrizerSupport A).Walk i i) (hc : p.IsCycle) :
    prodW (r A) p = 1 := by
  have hp : prodW A p = prodW A p.reverse := hb i p hc
  rw [prodW_r_eq_div, hp, div_self (prodW_ne_zero p.reverse)]

private lemma isPosSymmetrizable_of_potential (hs : SignOK A) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hedge : ∀ ⦃i j⦄, (symmetrizerSupport A).Adj i j → w j = w i * r A i j) :
    A.IsPosSymmetrizable := by
  refine ⟨w, hw, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    rfl
  rcases hs i j hij with hz | hp
  · simp only [hz.1, hz.2, mul_zero]
  · have h : (symmetrizerSupport A).Adj i j := ⟨hij, mul_ne_zero_iff.mp hp.ne'⟩
    rw [hedge h, mul_assoc, r, div_mul_cancel₀ _ h.2.2]

end Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scaled_entry_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    a * x * b⁻¹ = b * y * a⁻¹ ↔ a ^ 2 * x = b ^ 2 * y := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hb.ne' ha.ne']
  simp only [sq, mul_left_comm, mul_comm]

/-- Positive symmetrizing weights are squares of the positive diagonal entries
that conjugate a real matrix to a symmetric one. -/
private theorem isPosSymmetrizable_iff_diagonal_similarity (A : Matrix ι ι ℝ) :
    A.IsPosSymmetrizable ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
      (diagonal d * A * diagonal (fun i => (d i)⁻¹)).IsSymm := by
  constructor
  · rintro ⟨w, hw, hwA⟩
    have hd (i : ι) : 0 < Real.sqrt (w i) := Real.sqrt_pos.2 (hw i)
    refine ⟨fun i => Real.sqrt (w i), hd, IsSymm.ext fun i j => ?_⟩
    simp only [mul_diagonal, diagonal_mul]
    apply (scaled_entry_eq_iff (hd j) (hd i) _ _).2
    simpa only [Real.sq_sqrt (hw j).le, Real.sq_sqrt (hw i).le] using hwA j i
  · rintro ⟨d, hd, hs⟩
    refine ⟨fun i => d i ^ 2, fun i => pow_pos (hd i) _, fun i j => ?_⟩
    apply (scaled_entry_eq_iff (hd i) (hd j) _ _).1
    simpa only [mul_diagonal, diagonal_mul] using hs.apply j i

/-- Entrywise reciprocation of a positive diagonal gives the ordinary matrix inverse. -/
private theorem diagonal_reciprocal_eq_inv (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    diagonal (fun i => (d i)⁻¹) = (diagonal d)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  simp [diagonal_mul_diagonal, fun i => (hd i).ne']

/-- Positive symmetrizability is equivalent to symmetry after conjugation by a
positive diagonal matrix. -/
private theorem isPosSymmetrizable_iff_diagonal_similarity_inv (A : Matrix ι ι ℝ) :
    A.IsPosSymmetrizable ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
      (diagonal d * A * (diagonal d)⁻¹).IsSymm := by
  rw [isPosSymmetrizable_iff_diagonal_similarity]
  constructor <;> rintro ⟨d, hd, hs⟩ <;> refine ⟨d, hd, ?_⟩
  · rwa [← diagonal_reciprocal_eq_inv d hd]
  · rwa [diagonal_reciprocal_eq_inv d hd]

end Matrix

namespace Matrix

variable {ι : Type*} {A : Matrix ι ι ℝ} {w v : ι → ℝ}

/-- Two balancing weights have the same ratio at the endpoints of a support edge. -/
private theorem ratio_eq_of_adj (hw : ∀ i, 0 < w i)
    (hwb : ∀ i j, w i * A i j = w j * A j i)
    (hvb : ∀ i j, v i * A i j = v j * A j i) {i j : ι} (e : (symmetrizerSupport A).Adj i j) :
    v i / w i = v j / w j := by
  apply (div_eq_div_iff (hw i).ne' (hw j).ne').2
  apply mul_right_cancel₀ e.2.1
  calc
    v i * w j * A i j = (v i * A i j) * w j := by ac_rfl
    _ = (v j * A j i) * w j := by rw [hvb i j]
    _ = v j * (w j * A j i) := by ac_rfl
    _ = v j * (w i * A i j) := by rw [hwb i j]
    _ = v j * w i * A i j := (mul_assoc _ _ _).symm

/-- The weight ratio is unchanged along any support walk. -/
private theorem ratio_eq_of_walk (hw : ∀ i, 0 < w i)
    (hwb : ∀ i j, w i * A i j = w j * A j i)
    (hvb : ∀ i j, v i * A i j = v j * A j i) {i j : ι} (p : (symmetrizerSupport A).Walk i j) :
    v i / w i = v j / w j := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (ratio_eq_of_adj hw hwb hvb e).trans ih

/-- Relative to a positive balancing weight, all other positive balancing weights
are obtained by multiplying by a positive constant on each support component. -/
private theorem positive_balance_iff_component_scale (hw : ∀ i, 0 < w i)
    (hwb : ∀ i j, w i * A i j = w j * A j i) (v : ι → ℝ) :
    ((∀ i, 0 < v i) ∧ ∀ i j, v i * A i j = v j * A j i) ↔
      ∃ k : (symmetrizerSupport A).ConnectedComponent → ℝ,
        (∀ C, 0 < k C) ∧ ∀ i, v i = k ((symmetrizerSupport A).connectedComponentMk i) * w i := by
  constructor
  · rintro ⟨hv, hvb⟩
    let k : (symmetrizerSupport A).ConnectedComponent → ℝ :=
      ConnectedComponent.lift (fun i => v i / w i) (fun _ _ p _ => ratio_eq_of_walk hw hwb hvb p)
    refine ⟨k, fun C => C.ind (fun i => div_pos (hv i) (hw i)), fun i => ?_⟩
    exact (div_mul_cancel₀ (v i) (hw i).ne').symm
  · rintro ⟨k, hk, hkv⟩
    refine ⟨fun i => hkv i ▸ mul_pos (hk _) (hw i), fun i j => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rfl
    rw [hkv i, hkv j, mul_assoc, mul_assoc, ← hwb i j]
    by_cases hz : w i * A i j = 0
    · simp [hz]
    · have hz' : w j * A j i ≠ 0 := (hwb i j) ▸ hz
      have e : (symmetrizerSupport A).Adj i j :=
        ⟨hij, fun h => hz (by rw [h, mul_zero]), fun h => hz' (by rw [h, mul_zero])⟩
      rw [ConnectedComponent.connectedComponentMk_eq_of_adj e]

/-- **All positive symmetrizing weights, component by component.** Fix one positive solution
$w$ of $w_i a_{ij}=w_j a_{ji}$. Another vector is a positive solution exactly when it equals
$w$ multiplied by one positive scalar on each connected component of the support graph. These
scalars are uniquely determined. An isolated index is a component with its own free scale.

Source: This parameterization follows here from the balance equations. J. McKee and C. Smyth,
*Symmetrizable integer matrices having all their eigenvalues in the interval $[-2,2]$*,
Algebraic Combinatorics 3 (2020), no. 3, 775–789, [DOI](https://doi.org/10.5802/alco.113),
Proposition 4.15, p. 783, construct a scaling componentwise. Their uniqueness observation
after Lemma 4.5 on p. 781 concerns the symmetric matrix, not a fixed normalization of weights. -/
public theorem positive_balance_iff_unique_component_scale (hw : ∀ i, 0 < w i)
    (hwb : ∀ i j, w i * A i j = w j * A j i) (v : ι → ℝ) :
    ((∀ i, 0 < v i) ∧ ∀ i j, v i * A i j = v j * A j i) ↔
      ∃! k : (symmetrizerSupport A).ConnectedComponent → ℝ,
        (∀ C, 0 < k C) ∧ ∀ i, v i = k ((symmetrizerSupport A).connectedComponentMk i) * w i := by
  rw [positive_balance_iff_component_scale hw hwb v]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, hk, fun l hl => ?_⟩
    funext C
    exact C.ind fun i => mul_right_cancel₀ (hw i).ne' ((hl.2 i).symm.trans (hk.2 i))
  · exact ExistsUnique.exists

end Matrix

namespace Matrix
variable {ι : Type*} {A : Matrix ι ι ℝ}

private theorem sign_cycles_of_balance (hA : A.IsPosSymmetrizable) :
    SignOK A ∧ HasBalancedSimpleCycles A := by
  obtain ⟨w, hw, hbal⟩ := hA
  constructor
  · intro i j _
    by_cases hz : A j i = 0
    · left
      have hzero : w i * A i j = 0 := by rw [hbal, hz, mul_zero]
      exact ⟨(mul_eq_zero.mp hzero).resolve_left (hw i).ne', hz⟩
    · right
      have h : w i * (A i j * A j i) = w j * (A j i) ^ 2 := by
        rw [← mul_assoc, hbal i j, mul_assoc, sq]
      exact (mul_pos_iff_of_pos_left (hw i)).mp (h ▸ mul_pos (hw j) (sq_pos_of_ne_zero hz))
  · have hedge {i j} (h : (symmetrizerSupport A).Adj i j) : w i * r A i j = w j := by
      rw [r, ← mul_div_assoc, hbal i j, mul_div_cancel_right₀ _ h.2.2]
    have telescope {i j} (p : (symmetrizerSupport A).Walk i j) : w i * prodW (r A) p = w j := by
      induction p with
      | nil => rw [prodW_nil, mul_one]
      | cons h _ ih => rw [prodW_cons, ← mul_assoc, hedge h, ih]
    intro i p _
    have hone : prodW (r A) p = 1 := by
      apply mul_left_cancel₀ (hw i).ne'
      rw [telescope, mul_one]
    rw [prodW_r_eq_div] at hone
    exact (div_eq_one_iff_eq (prodW_ne_zero p.reverse)).mp hone

/-- **Positive symmetrizing weights from sign symmetry and simple cycles.** A real matrix
admits positive weights $w_i$ with $w_i a_{ij}=w_j a_{ji}$ precisely when opposite off-diagonal
entries are either both zero or have the same nonzero sign, and the two products agree on every
simple cycle of its support graph. A simple cycle is a closed walk of length at least three
whose vertices are distinct apart from its endpoints. The diagonal entries are unrestricted.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), Proposition 4.15, p. 783
([publisher PDF](https://alco.centre-mersenne.org/item/10.5802/alco.113.pdf#page=10)).
The proposition treats all finite real matrices and tests arbitrary index cycles. Its authors
call sufficiency well known, citing R. W. Carter (2005) as an example; that book was not read.
The reduction to simple support cycles and the unrestricted index type are proved here. -/
public theorem isPosSymmetrizable_iff_sign_simpleCycles (A : Matrix ι ι ℝ) :
    A.IsPosSymmetrizable ↔ (∀ i j, i ≠ j → (A i j = 0 ∧ A j i = 0) ∨ 0 < A i j * A j i) ∧
      HasBalancedSimpleCycles A := by
  constructor
  · exact sign_cycles_of_balance
  · rintro ⟨hs, hc⟩
    have hall := prodW_closed_eq_one (G := symmetrizerSupport A) (r A) (fun h => r_mul_reverse h)
      (fun _ p hp => prodW_r_eq_one_of_isCycle hc p hp)
    obtain ⟨w, hw, he⟩ := exists_pos_potential_of_closed_walks (fun h => r_pos hs h) hall
    exact isPosSymmetrizable_of_potential hs w hw (fun {_ _} h => he h)

/-- **Positive diagonal similarity to a symmetric matrix.** A finite real square matrix $A$
admits a positive diagonal $D$ with $DAD^{-1}$ symmetric if and only if its opposite entries
have matching signs and its forward and reverse products agree on every simple support cycle.
The squares of the entries of $D$ are the corresponding left symmetrizing weights.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), Proposition 4.15, printed p. 783 (PDF p. 10).
Their convention is $D^{-1}AD$, and their cycles may repeat indices. Inverting the positive
diagonal exchanges the two conventions. They cite Carter (2005) for prior sufficiency; that
book was not read. -/
public theorem exists_pos_diagonal_similarity_iff [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * A * (diagonal d)⁻¹).IsSymm) ↔
      (∀ i j, i ≠ j → (A i j = 0 ∧ A j i = 0) ∨ 0 < A i j * A j i) ∧ HasBalancedSimpleCycles A :=
  (isPosSymmetrizable_iff_diagonal_similarity_inv A).symm.trans
    (isPosSymmetrizable_iff_sign_simpleCycles A)

end Matrix
