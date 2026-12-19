/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.TriangleChamberStars
public import Mathlib.Data.Fin.Tuple.Sort
public import MathlibExt.Analysis.Convex.BarycentricSimplexMesh

/-! # Sorting the three barycentric weights of a triangle -/

public noncomputable section
open Set Convexity Function
namespace TriangleSurface
namespace SortedTriangle
local notation "Δ" => StdSimplex ℝ (Fin 3)
local notation "Perm" => Equiv.Perm (Fin 3)

def raw (p : Perm) (w : Δ) : Δ :=
  triple p (w.weights 0 + w.weights 1 / 2 + w.weights 2 / 3)
    (w.weights 1 / 2 + w.weights 2 / 3) (w.weights 2 / 3)
    (by positivity) (by positivity) (by positivity) (by
      have s := w.total_of_fintype; rw [Fin.sum_univ_three] at s; linarith)

lemma raw_apply (p : Perm) (w : Δ) (i : Fin 3) : (raw p w).weights (p i) =
    ![w.weights 0 + w.weights 1 / 2 + w.weights 2 / 3, w.weights 1 / 2 + w.weights 2 / 3,
      w.weights 2 / 3] i := triple_apply ..

lemma raw_continuous (p : Perm) : Continuous (raw p) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff.mpr
  apply continuous_pi; intro i; obtain ⟨j, rfl⟩ := p.surjective i
  change Continuous (fun w : Δ ↦ (raw p w).weights (p j)); simp only [raw_apply]
  fin_cases j <;> dsimp <;> fun_prop

lemma ordered (p : Perm) (w : Δ) : Antitone ((raw p w).weights ∘ p) := by
  have h0 : 0 ≤ w.weights (0 : Fin 3) := w.nonneg _
  have h1 : 0 ≤ w.weights (1 : Fin 3) := w.nonneg _
  intro i j h; change (raw p w).weights (p j) ≤ (raw p w).weights (p i)
  simp only [raw_apply]; fin_cases i <;> fin_cases j <;> first
    | exact le_rfl
    | dsimp at *; omega
    | dsimp; linarith only [h0, h1]

private def inverseWeights (p : Perm) (w : Δ) (h : Antitone (w.weights ∘ p)) : Δ :=
  let a := w.weights (p 0); let b := w.weights (p 1); let c := w.weights (p 2)
  triple (.refl _) (a - b) (2 * (b - c)) (3 * c)
    (sub_nonneg.mpr (h (show (0 : Fin 3) ≤ 1 by decide)))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (h (show (1 : Fin 3) ≤ 2 by decide))))
    (mul_nonneg (by norm_num) (w.nonneg _)) (by
      have sum := Equiv.sum_comp p (fun i ↦ w.weights i)
      rw [w.total_of_fintype, Fin.sum_univ_three] at sum; dsimp [a, b, c] at *; linarith)

lemma exists_raw (w : Δ) (p : Perm) (h : Antitone (w.weights ∘ p)) : ∃ u, raw p u = w := by
  refine ⟨inverseWeights p w h, ?_⟩; apply StdSimplex.ext; apply Finsupp.ext; intro i
  obtain ⟨j, rfl⟩ := p.surjective i
  have e (k : Fin 3) : (inverseWeights p w h).weights k =
      ![w.weights (p 0) - w.weights (p 1),
        2 * (w.weights (p 1) - w.weights (p 2)), 3 * w.weights (p 2)] k :=
    triple_apply (Equiv.refl _) _ _ _ _ _ _ _ k
  rw [raw_apply]; simp only [e]; fin_cases j <;> dsimp <;> ring

lemma covering (w : Δ) : ∃ p u, raw p u = w :=
  ⟨Tuple.sortDesc w.weights, exists_raw w _ (Tuple.antitone_sortDesc _)⟩

lemma covered_side (w : Δ) (i : Fin 3) (hi : w.weights i = 0) :
    ∃ p u, raw p u = w ∧ p 2 = i ∧ u.weights 2 = 0 := by
  let p := Tuple.sortDesc w.weights; have anti := Tuple.antitone_sortDesc w.weights
  have bottom : w.weights (p 2) = 0 := by
    have z : w.weights (p 2) ≤ w.weights (p (p.symm i)) := anti (show p.symm i ≤ 2 by omega)
    rw [p.apply_symm_apply, hi] at z; exact le_antisymm z (w.nonneg _)
  let q := p.trans (Equiv.swap (p 2) i)
  have tie (k : Fin 3) : w.weights (q k) = w.weights (p k) := by
    change w.weights (Equiv.swap (p 2) i (p k)) = _
    rw [Equiv.swap_apply_def]; split_ifs <;> grind
  have ord : Antitone (w.weights ∘ q) := by intro j k le; simpa only [comp_apply, tie] using anti le
  obtain ⟨u, hu⟩ := exists_raw w q ord
  have endpt : q 2 = i := Equiv.swap_apply_left ..
  refine ⟨q, u, hu, endpt, ?_⟩
  have eq := raw_apply q u 2; rw [hu, endpt, hi] at eq; change 0 = u.weights 2 / 3 at eq; linarith

lemma reindex (p g : Perm) (w : Δ) : raw (p.trans g) w = (raw p w).map g := by
  apply StdSimplex.ext; apply Finsupp.ext; intro i; obtain ⟨j, rfl⟩ := (p.trans g).surjective i
  rw [raw_apply]; change _ = ((raw p w).map g).weights (g (p j))
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective g.injective, raw_apply]

private def sw (b : Bool) : Perm := if b then Equiv.swap 1 2 else Equiv.swap 0 1
private def word : Fin 6 → List Bool :=
  ![[],[false],[true],[false, true],[true, false],[false, true, false]]
private def prod : List Bool → Perm | [] => 1 | b::bs => (prod bs).trans (sw b)
private lemma enum : ∀ s : Perm, ∃ k : Fin 6, prod (word k) = s ∧
    (false ∈ word k → s 0 ≠ 0) ∧ (true ∈ word k → s 2 ≠ 2) := by decide

-- Two sorted labels of one point have the same chamber weights. Their permutations differ
-- only by adjacent transpositions across walls on which the corresponding weight vanishes.
lemma fiber {p q : Perm} {w v : Δ} (h : raw p w = raw q v) : w = v ∧
    Relation.EqvGen (fun p q : Perm ↦ ∃ b : Bool, w.weights (if b then 1 else 0) = 0 ∧
      q = (if b then Equiv.swap 1 2 else Equiv.swap 0 1).trans p) p q := by
  let W := raw p w
  have hp : Antitone (W.weights ∘ p) := ordered p w
  have hq : Antitone (W.weights ∘ q) := by rw [show W = raw q v from h]; exact ordered q v
  have equal (j : Fin 3) : W.weights (p j) = W.weights (q j) :=
    congrFun (Tuple.unique_antitone hp hq) j
  have x (j : Fin 3) := (raw_apply p w j).symm.trans ((equal j).trans
    ((congrArg (fun z : Δ ↦ z.weights (q j)) h).trans (raw_apply q v j)))
  have x0 := x 0; have x1 := x 1; have x2 := x 2
  dsimp at x0 x1 x2
  have wv : w = v := by
    apply StdSimplex.ext; apply Finsupp.ext; intro j; fin_cases j
    · change w.weights 0 = v.weights 0; linarith only [x0, x1]
    · change w.weights 1 = v.weights 1; linarith only [x1, x2]
    · change w.weights 2 = v.weights 2; linarith only [x2]
  refine ⟨wv, ?_⟩
  let s := q.trans p.symm
  obtain ⟨k, hk, lo, hi⟩ := enum s
  have fix (j : Fin 3) : W.weights (p j) = W.weights (p (s j)) := by simpa [s] using equal j
  have low : s 0 ≠ 0 → w.weights 0 = 0 := by
    intro ne
    have z := hp (show (1 : Fin 3) ≤ s 0 by omega)
    change W.weights (p (s 0)) ≤ _ at z
    rw [←fix] at z; change (raw p w).weights (p 0) ≤ (raw p w).weights (p 1) at z
    rw [raw_apply, raw_apply] at z; dsimp at z
    have h0 : 0 ≤ w.weights (0 : Fin 3) := w.nonneg _
    linarith only [h0, z]
  have high : s 2 ≠ 2 → w.weights 1 = 0 := by
    intro ne
    have z := hp (show s 2 ≤ (1 : Fin 3) by omega)
    change W.weights (p 1) ≤ W.weights (p (s 2)) at z
    rw [←fix] at z; change (raw p w).weights (p 1) ≤ (raw p w).weights (p 2) at z
    rw [raw_apply, raw_apply] at z; dsimp at z
    have h1 : 0 ≤ w.weights (1 : Fin 3) := w.nonneg _
    linarith only [h1, z]
  let rel (p q : Perm) := ∃ b : Bool, w.weights (if b then 1 else 0) = 0 ∧ q = (sw b).trans p
  have path (l : List Bool) (p : Perm) (ok : ∀ b ∈ l, w.weights (if b then 1 else 0) = 0) :
      Relation.EqvGen rel p ((prod l).trans p) := by
    induction l generalizing p with
    | nil => exact .refl _
    | cons b l ih =>
      have step : rel p ((sw b).trans p) := ⟨b, ok b (by simp), rfl⟩
      exact .trans _ _ _ (.rel _ _ step) (ih _ (fun j hj ↦ ok j (by simp [hj])))
  have result := path (word k) p (by
    intro b hb; cases b
    · exact low (lo hb)
    · exact high (hi hb))
  rw [hk] at result
  have hs : s.trans p = q := Equiv.ext (fun j ↦ p.apply_symm_apply (q j))
  rw [hs] at result; exact result

-- The sorted-coordinate triangle is the dimension-two instance of the existing
-- prefix-centroid child, evaluated in any affine realization of its parent triangle.
/-- **Sorted triangle weights evaluate the prefix-centroid child in its parent.**

Let $v_0, v_1, v_2$ be the vertices of an affine real triangle and $p$ a permutation of
$\{0, 1, 2\}$. The child triangle `BarycentricSimplexMesh.child` has vertices
$c_0 = v_{p(0)}$, $c_1 = (v_{p(0)} + v_{p(1)})/2$ and $c_2 = (v_0 + v_1 + v_2)/3$. For
nonnegative weights $w_0, w_1, w_2$ with sum $1$, the point $w_0c_0 + w_1c_1 + w_2c_2$ is the
point with weights $w_0 + w_1/2 + w_2/3$, $w_1/2 + w_2/3$ and $w_2/3$ at $v_{p(0)}$, $v_{p(1)}$
and $v_{p(2)}$ (the weight vector `raw p w`).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
lemma child_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Affine.Simplex ℝ V 2) (p : Perm) (w : Δ) :
    ∑ j, w.weights j • (MathlibExt.Analysis.Convex.BarycentricSimplexMesh.child S p).points j =
      ∑ i, (raw p w).weights i • S.points i := by
  let rank (i : Fin 3) := S.points (p i)
  have vertex (j : Fin 3) :
      (MathlibExt.Analysis.Convex.BarycentricSimplexMesh.child S p).points j =
        (j.val + 1 : ℝ)⁻¹ • ∑ i ∈ Finset.Iic j, rank i := by
    change (Finset.Iic j).centroid ℝ rank = _
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      ((Finset.Iic j).sum_centroidWeights_eq_one_of_nonempty ℝ Finset.nonempty_Iic)]
    simp [Finset.centroidWeights_apply, Fin.card_Iic, Finset.smul_sum]
  rw [← Equiv.sum_comp p (fun i ↦ (raw p w).weights i • S.points i)]
  simp only [raw_apply, vertex, Fin.sum_univ_three]
  have h₀ : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h₁ : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h₂ : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
  rw [h₀, h₁, h₂]; simp [Fin.sum_univ_three, rank]; module

end SortedTriangle
end TriangleSurface
