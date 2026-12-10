/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.LinearCombination

/-!
# The dense model theorem for the hypergraph cut norm

Let `G` be a finite abelian group and `m` a natural number. For `f : G → ℝ` the arithmetic cut
norm `arithCutNorm m f` is the largest value of
`|𝔼_{x ∈ G^{m+1}} f(x₀ + ⋯ + x_m) ∏ᵢ 1_{Aᵢ}(x with coordinate i removed)|` over all families of
sets `Aᵢ ⊆ G^m` (Conlon–Fox–Zhao, Eq. (9)). The dense model theorem says that a function `f`
dominated by a pseudorandom majorant `ν` (one with `‖ν - 1‖` small in this norm) is close in the
same norm to a function `g` with `0 ≤ g ≤ 1` (Conlon–Fox–Zhao, Theorem 5.1).

## Proof

We follow the Hahn–Banach proof of Conlon, Fox and Zhao, Section 5. Writing
`⟨h, u⟩ = 𝔼_x h(x) u(x)`, the cut statistic of `h` against a family `A` equals `⟨h, φ_A⟩` for the
generalized convolution `φ_A` of the indicators of the `Aᵢ`. The products `φ_A φ_B` are averages
of further `φ_C` (Lemma 5.2), so the symmetric convex hull `B*` of all `φ_A` is a compact convex
set closed under pointwise multiplication on which `|⟨h, u⟩| ≤ ‖h‖`. Separating `f` from the
closed convex set `{g : 0 ≤ g ≤ 1 + ε/2} + {h : ‖h‖ ≤ ε/2}` produces `ψ` with `(ε/2) ψ ∈ B*`;
approximating `max 0 ·` by a polynomial (Weierstrass) and using the multiplicative closure of `B*`
then contradicts the pseudorandomness of `ν`.

## References

* W. T. Gowers, *Decompositions, approximate structure, transference, and the Hahn–Banach
  theorem*, Bull. London Math. Soc. 42 (2010) 573–606.
* O. Reingold, L. Trevisan, M. Tulsiani and S. Vadhan, *Dense subsets of pseudorandom sets*,
  49th Annual IEEE Symposium on Foundations of Computer Science (2008) 76–85.
* Y. Zhao, *An arithmetic transference proof of a relative Szemerédi theorem*, Math. Proc.
  Cambridge Philos. Soc. 156 (2014) 255–261.
* D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014) 257–291; numbering of arXiv:1403.2957v2, Section 5.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace MathlibExt.Combinatorics.Additive.DenseModel

/-- The **arithmetic cut norm** of `f : G → ℝ` (Conlon–Fox–Zhao, Eq. (9)): the supremum, over all
families `A` of `m + 1` subsets of `G^m`, of
`|𝔼_{x ∈ G^{m+1}} f(x₀ + ⋯ + x_m) ∏ᵢ 1_{A i}(x ∘ i.succAbove)|`, where `x ∘ i.succAbove` is `x`
with its `i`-th coordinate removed.

For `m ≥ 1` this is a norm: singleton sets `A i` isolate any single tuple `x`. At `m = 0` it
reduces to the possibly degenerate absolute-mean seminorm: `G^0` has exactly one point, so each
`A i` is empty or everything, and `arithCutNorm 0 f = |𝔼 x, f x|`, which vanishes on nonzero
functions of mean zero. -/
public noncomputable def arithCutNorm {G : Type*} [AddCommGroup G] [Fintype G]
    [Nonempty G] [DecidableEq G] (m : ℕ) (f : G → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ A : Fin (m + 1) → Finset (Fin m → G),
    r = |𝔼 x : Fin (m + 1) → G,
      f (∑ j, x j) * ∏ i : Fin (m + 1), if (x ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0| }

section Pair

variable {G : Type*} [Fintype G]

/-- Pairing `⟨h, u⟩ = 𝔼_x h(x) u(x)`, as a linear functional of `h`. -/
private noncomputable def pair (u : G → ℝ) : (G → ℝ) →ₗ[ℝ] ℝ where
  toFun h := 𝔼 x, h x * u x
  map_add' h k := by simp only [Pi.add_apply, add_mul, Finset.expect_add_distrib]
  map_smul' c h := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_expect]

private theorem pair_apply (u h : G → ℝ) : pair u h = 𝔼 x, h x * u x := rfl

private theorem pair_comm (u h : G → ℝ) : pair u h = pair h u :=
  Finset.expect_congr rfl fun _ _ => mul_comm _ _

private theorem pair_smul_left (c : ℝ) (u h : G → ℝ) : pair (c • u) h = c * pair u h := by
  rw [pair_comm, map_smul, smul_eq_mul, pair_comm]

/-- Hahn–Banach separation in `G → ℝ`, with the functional written as a pairing. -/
private theorem separate [Nonempty G] {K : Set (G → ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    {p : G → ℝ} (hp : p ∉ K) : ∃ φ : G → ℝ, ∃ u : ℝ, (∀ a ∈ K, pair φ a < u) ∧ u < pair φ p := by
  classical
  obtain ⟨L, u, hL, hu⟩ := geometric_hahn_banach_closed_point hK hKc hp
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ a : G → ℝ, L a =
      pair (fun x => (Fintype.card G : ℝ) * L (fun j => if x = j then 1 else 0)) a := by
    intro a
    have h := LinearMap.pi_apply_eq_sum_univ (L : (G → ℝ) →ₗ[ℝ] ℝ) a
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [pair_apply, Fintype.expect_eq_sum_div_card, h, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcc : (Fintype.card G : ℝ) * (Fintype.card G : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hc
    rw [smul_eq_mul]
    linear_combination (-(a x * L (fun j => if x = j then 1 else 0))) * hcc
  refine ⟨fun x => (Fintype.card G : ℝ) * L (fun j => if x = j then 1 else 0), u,
    fun a ha => ?_, ?_⟩
  · rw [← key]
    exact hL a ha
  · rw [← key]
    exact hu

end Pair

section CompleteSum

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- The point of `G^{m+1}` with coordinates summing to `z` whose last `m` coordinates are `y`. -/
private def completeSum (z : G) (y : Fin m → G) : Fin (m + 1) → G :=
  Fin.cons (z - ∑ j, y j) y

private theorem sum_completeSum (z : G) (y : Fin m → G) : ∑ i, completeSum z y i = z := by
  simp [completeSum, Fin.sum_cons]

private theorem completeSum_add (z : G) (y w : Fin m → G) :
    completeSum z (y + w) = completeSum z y + completeSum 0 w := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [completeSum, Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib]
    abel
  | succ j => simp only [completeSum, Fin.cons_succ, Pi.add_apply]

private def completeSumEquiv : G × (Fin m → G) ≃ (Fin (m + 1) → G) where
  toFun p := completeSum p.1 p.2
  invFun x := (∑ i, x i, Fin.tail x)
  left_inv p := by
    obtain ⟨z, y⟩ := p
    simp [completeSum, Fin.sum_cons, Fin.tail_cons]
  right_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [completeSum, Fin.sum_univ_succ, Fin.tail]
    | succ j => simp [completeSum, Fin.tail]

end CompleteSum

section Aux

variable {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] {m : ℕ}

/-- The cut statistic of `f` against the family `A`. -/
private noncomputable def cutVal (m : ℕ) (f : G → ℝ) (A : Fin (m + 1) → Finset (Fin m → G)) :
    ℝ :=
  𝔼 x : Fin (m + 1) → G,
    f (∑ j, x j) * ∏ i : Fin (m + 1), if (x ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0

omit [Nonempty G] in
private theorem cut_set_eq (m : ℕ) (f : G → ℝ) :
    { r : ℝ | ∃ A : Fin (m + 1) → Finset (Fin m → G), r = |cutVal m f A| } =
      Set.range (fun A => |cutVal m f A|) :=
  Set.ext fun _ => ⟨fun ⟨A, h⟩ => ⟨A, h.symm⟩, fun ⟨A, h⟩ => ⟨A, h.symm⟩⟩

private theorem abs_cutVal_le (m : ℕ) (f : G → ℝ) (A : Fin (m + 1) → Finset (Fin m → G)) :
    |cutVal m f A| ≤ arithCutNorm m f := by
  have hfin := cut_set_eq m f ▸ Set.finite_range (fun A => |cutVal m f A|)
  exact le_csSup hfin.bddAbove ⟨A, rfl⟩

private theorem arithCutNorm_le_iff' (m : ℕ) (f : G → ℝ) {c : ℝ} :
    arithCutNorm m f ≤ c ↔ ∀ A, |cutVal m f A| ≤ c := by
  constructor
  · intro h A
    exact (abs_cutVal_le m f A).trans h
  · intro h
    refine csSup_le ⟨_, ⟨fun _ => ∅, rfl⟩⟩ ?_
    rintro r ⟨A, rfl⟩
    exact h A

/-- The generalized convolution of the indicators of the sets `A i` (Conlon–Fox–Zhao, Section 5):
`indConv A z = 𝔼_{x : x₀ + ⋯ + x_m = z} ∏ᵢ 1_{A i}(x ∘ i.succAbove)`. -/
private noncomputable def indConv (A : Fin (m + 1) → Finset (Fin m → G)) (z : G) : ℝ :=
  𝔼 y : Fin m → G, ∏ i : Fin (m + 1),
    if (completeSum z y ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0

omit [Nonempty G] in
private theorem cutVal_eq (f : G → ℝ) (A : Fin (m + 1) → Finset (Fin m → G)) :
    cutVal m f A = 𝔼 z, f z * indConv A z := by
  unfold cutVal indConv
  refine (Fintype.expect_equiv completeSumEquiv
    (fun p : G × (Fin m → G) => f p.1 *
      ∏ i : Fin (m + 1), if (completeSum p.1 p.2 ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0)
    _ (fun p => ?_)).symm.trans ?_
  · change _ = f (∑ j, completeSum p.1 p.2 j) *
      ∏ i : Fin (m + 1), if (completeSum p.1 p.2 ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0
    rw [sum_completeSum]
  · rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Finset.mul_expect]

omit [Nonempty G] in
private theorem cutVal_eq_pair (f : G → ℝ) (A : Fin (m + 1) → Finset (Fin m → G)) :
    cutVal m f A = pair (indConv A) f :=
  cutVal_eq f A

omit [Nonempty G] in
private theorem indConv_nonneg (A : Fin (m + 1) → Finset (Fin m → G)) (z : G) :
    0 ≤ indConv A z :=
  Finset.expect_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

private theorem indConv_le_one (A : Fin (m + 1) → Finset (Fin m → G)) (z : G) :
    indConv A z ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ => by split_ifs <;> norm_num)

private theorem indConv_univ (z : G) :
    indConv (fun _ : Fin (m + 1) => (univ : Finset (Fin m → G))) z = 1 := by
  simp [indConv]

/-- The family used in Lemma 5.2: the sets `A i` cut down by a shift of the sets `B i`. -/
private def mulFamily (A B : Fin (m + 1) → Finset (Fin m → G)) (w : Fin m → G) :
    Fin (m + 1) → Finset (Fin m → G) :=
  fun i => (A i).filter (fun v => v + completeSum 0 w ∘ i.succAbove ∈ B i)

omit [Nonempty G] in
/-- **Lemma 5.2** of Conlon–Fox–Zhao: a product of two generalized convolutions is an average of
generalized convolutions. -/
private theorem indConv_mul (A B : Fin (m + 1) → Finset (Fin m → G)) (z : G) :
    indConv A z * indConv B z = 𝔼 w : Fin m → G, indConv (mulFamily A B w) z := by
  unfold indConv
  rw [Finset.expect_mul_expect]
  calc _ = 𝔼 y : Fin m → G, 𝔼 w : Fin m → G,
        (∏ i : Fin (m + 1), if (completeSum z y ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0) *
          ∏ i : Fin (m + 1),
            if (completeSum z (y + w) ∘ i.succAbove) ∈ B i then (1 : ℝ) else 0 := by
        refine Finset.expect_congr rfl fun y _ => ?_
        exact Fintype.expect_equiv (Equiv.addLeft y).symm _ _ fun y' => by simp
    _ = _ := by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun y _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [mulFamily, Finset.mem_filter, completeSum_add, Pi.add_comp]
        split_ifs <;> simp_all

variable (G m) in
/-- The convolutions `indConv A` and their negatives. -/
private noncomputable def gens : Set (G → ℝ) :=
  Set.range (indConv : (Fin (m + 1) → Finset (Fin m → G)) → G → ℝ) ∪
    Set.range (fun A : Fin (m + 1) → Finset (Fin m → G) => -indConv A)

variable (G m) in
/-- The symmetric convex hull `B*` of the generalized convolutions. -/
private noncomputable def bstar : Set (G → ℝ) := convexHull ℝ (gens G m)

omit [Nonempty G] in
private theorem bstar_convex : Convex ℝ (bstar G m) := convex_convexHull ℝ _

omit [Nonempty G] in
private theorem bstar_isClosed : IsClosed (bstar G m) := by
  have hfin : (gens G m).Finite := (Set.finite_range _).union (Set.finite_range _)
  exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed

omit [Nonempty G] in
private theorem indConv_mem (A : Fin (m + 1) → Finset (Fin m → G)) : indConv A ∈ bstar G m :=
  subset_convexHull ℝ _ (Set.mem_union_left _ ⟨A, rfl⟩)

omit [Nonempty G] in
private theorem neg_indConv_mem (A : Fin (m + 1) → Finset (Fin m → G)) :
    -indConv A ∈ bstar G m :=
  subset_convexHull ℝ _ (Set.mem_union_right _ ⟨A, rfl⟩)

omit [Nonempty G] in
private theorem neg_mem_bstar {u : G → ℝ} (hu : u ∈ bstar G m) : -u ∈ bstar G m := by
  have hsub : gens G m ⊆ -bstar G m := by
    rintro v (⟨A, rfl⟩ | ⟨A, rfl⟩)
    · exact Set.mem_neg.2 (neg_indConv_mem A)
    · exact Set.mem_neg.2 (by simpa using indConv_mem A)
  exact Set.mem_neg.1 (convexHull_min hsub bstar_convex.neg hu)

private theorem one_mem_bstar : (1 : G → ℝ) ∈ bstar G m := by
  have h : indConv (fun _ : Fin (m + 1) => (univ : Finset (Fin m → G))) = 1 :=
    funext indConv_univ
  exact h ▸ indConv_mem _

private theorem zero_mem_bstar : (0 : G → ℝ) ∈ bstar G m := by
  have h := bstar_convex (one_mem_bstar (G := G) (m := m))
    (neg_mem_bstar (one_mem_bstar (G := G) (m := m)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [smul_neg, add_neg_cancel] at h

private theorem abs_le_one_of_mem {u : G → ℝ} (hu : u ∈ bstar G m) (x : G) : |u x| ≤ 1 := by
  have hsub : gens G m ⊆ Set.univ.pi fun _ : G => Set.Icc (-1 : ℝ) 1 := by
    rintro v (⟨A, rfl⟩ | ⟨A, rfl⟩) <;> refine Set.mem_univ_pi.2 fun y => ?_
    · exact ⟨by linarith [indConv_nonneg A y], indConv_le_one A y⟩
    · simp only [Pi.neg_apply, Set.mem_Icc, neg_le_neg_iff]
      exact ⟨indConv_le_one A y, by linarith [indConv_nonneg A y]⟩
  exact abs_le.2 (Set.mem_univ_pi.1
    (convexHull_min hsub (convex_pi fun _ _ => convex_Icc _ _) hu) x)

private theorem abs_pair_le {u : G → ℝ} (hu : u ∈ bstar G m) (h : G → ℝ) :
    |pair u h| ≤ arithCutNorm m h := by
  have hsub : gens G m ⊆ (pair h) ⁻¹' Set.Icc (-arithCutNorm m h) (arithCutNorm m h) := by
    rintro v (⟨A, rfl⟩ | ⟨A, rfl⟩)
    · exact abs_le.1 (by rw [pair_comm, ← cutVal_eq_pair]; exact abs_cutVal_le m h A)
    · have := abs_cutVal_le m h A
      rw [cutVal_eq_pair, pair_comm] at this
      rw [Set.mem_preimage, map_neg]
      exact abs_le.1 (by rwa [abs_neg])
  have := convexHull_min hsub ((convex_Icc _ _).linear_preimage (pair h)) hu
  rw [pair_comm]
  exact abs_le.2 this

private theorem indConv_mul_mem (A B : Fin (m + 1) → Finset (Fin m → G)) :
    indConv A * indConv B ∈ bstar G m := by
  have hc : (Fintype.card (Fin m → G) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hfun : indConv A * indConv B =
      ∑ w : Fin m → G, (Fintype.card (Fin m → G) : ℝ)⁻¹ • indConv (mulFamily A B w) := by
    funext z
    rw [Pi.mul_apply, indConv_mul, Fintype.expect_eq_sum_div_card, Finset.sum_apply,
      div_eq_inv_mul, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine Convex.sum_mem (convex_convexHull ℝ _) (fun _ _ => by positivity) ?_
    (fun w _ => subset_convexHull ℝ _ (Set.mem_union_left _ ⟨mulFamily A B w, rfl⟩))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

private theorem gens_mul_mem {φ ψ : G → ℝ} (hφ : φ ∈ gens G m) (hψ : ψ ∈ gens G m) :
    φ * ψ ∈ bstar G m := by
  rcases hφ with ⟨A, rfl⟩ | ⟨A, rfl⟩ <;> rcases hψ with ⟨B, rfl⟩ | ⟨B, rfl⟩
  · exact indConv_mul_mem A B
  · simpa only [mul_neg] using neg_mem_bstar (indConv_mul_mem A B)
  · simpa only [neg_mul] using neg_mem_bstar (indConv_mul_mem A B)
  · simpa only [neg_mul_neg] using indConv_mul_mem A B

/-- `B*` is closed under pointwise multiplication. -/
private theorem mul_mem_bstar {u v : G → ℝ} (hu : u ∈ bstar G m) (hv : v ∈ bstar G m) :
    u * v ∈ bstar G m := by
  have h1 : ∀ φ ∈ gens G m, ∀ w ∈ bstar G m, φ * w ∈ bstar G m := fun φ hφ =>
    convexHull_min (t := LinearMap.mulLeft ℝ φ ⁻¹' bstar G m)
      (fun ψ hψ => by
        rw [Set.mem_preimage, LinearMap.mulLeft_apply]
        exact gens_mul_mem hφ hψ)
      (bstar_convex.linear_preimage _)
  have h2 := convexHull_min (s := gens G m) (t := LinearMap.mulRight ℝ v ⁻¹' bstar G m)
    (fun φ hφ => by
      rw [Set.mem_preimage, LinearMap.mulRight_apply]
      exact h1 φ hφ v hv)
    (bstar_convex.linear_preimage _) hu
  rwa [Set.mem_preimage, LinearMap.mulRight_apply] at h2

private theorem pow_mem_bstar {u : G → ℝ} (hu : u ∈ bstar G m) (n : ℕ) : u ^ n ∈ bstar G m := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_bstar
  | succ n ih => rw [pow_succ]; exact mul_mem_bstar ih hu

private theorem convex_abs_le {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {u | |ℓ u| ≤ c} := by
  have : {u | |ℓ u| ≤ c} = ℓ ⁻¹' Set.Icc (-c) c := by
    ext u
    simp [abs_le]
  rw [this]
  exact (convex_Icc _ _).linear_preimage ℓ

/-- **Duality step.** If `⟨h, ψ⟩ ≤ 1` whenever `‖h‖ ≤ δ`, then `δ ψ ∈ B*`. -/
private theorem smul_mem_bstar {δ : ℝ} (hδ : 0 < δ) (ψ : G → ℝ)
    (hψ : ∀ h : G → ℝ, arithCutNorm m h ≤ δ → pair ψ h ≤ 1) : δ • ψ ∈ bstar G m := by
  by_contra hn
  obtain ⟨φ, u, hB, hu⟩ := separate bstar_convex bstar_isClosed hn
  have hu0 : 0 < u := by
    have := hB 0 zero_mem_bstar
    rwa [map_zero] at this
  have hbound : ∀ A, |pair φ (indConv A)| < u := fun A => by
    have h1 := hB _ (neg_indConv_mem A)
    rw [map_neg] at h1
    exact abs_lt.2 ⟨by linarith, hB _ (indConv_mem A)⟩
  have hN : arithCutNorm m ((δ / u) • φ) ≤ δ := by
    rw [arithCutNorm_le_iff']
    intro A
    rw [cutVal_eq_pair, map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos hδ hu0),
      pair_comm (indConv A) φ]
    calc δ / u * |pair φ (indConv A)| ≤ δ / u * u := by gcongr; exact (hbound A).le
      _ = δ := div_mul_cancel₀ δ hu0.ne'
  have h1 := hψ _ hN
  rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_le_one hu0] at h1
  rw [map_smul, smul_eq_mul, pair_comm] at hu
  linarith

/-- The polynomial bound: `|⟨h, P ∘ ψ⟩| ≤ R ‖h‖` when `δ ψ ∈ B*`. -/
private theorem poly_bound (P : Polynomial ℝ) {δ : ℝ} (hδ : 0 < δ) (ψ : G → ℝ)
    (hstar : δ • ψ ∈ bstar G m) (h : G → ℝ) :
    |pair (fun x => P.eval (ψ x)) h| ≤
      (∑ i ∈ range (P.natDegree + 1), |P.coeff i| * δ⁻¹ ^ i) * arithCutNorm m h := by
  have hq : (fun x => P.eval (ψ x)) =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i * δ⁻¹ ^ i) • (δ • ψ) ^ i := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
      Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← mul_assoc, mul_assoc (P.coeff i), ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow,
      mul_one]
  rw [hq, pair_comm, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hδ.le) i)]
  gcongr
  rw [pair_comm]
  exact abs_pair_le (pow_mem_bstar hstar i) h

private theorem abs_expect_le_aux (m : ℕ) (f : G → ℝ) : |𝔼 x : G, f x| ≤ arithCutNorm m f := by
  have := abs_cutVal_le m f fun _ => univ
  simpa only [cutVal_eq, indConv_univ, mul_one] using this

private theorem arithCutNorm_add_le_aux (m : ℕ) (f g : G → ℝ) :
    arithCutNorm m (f + g) ≤ arithCutNorm m f + arithCutNorm m g := by
  rw [arithCutNorm_le_iff']
  intro A
  rw [cutVal_eq_pair, map_add, ← cutVal_eq_pair, ← cutVal_eq_pair]
  exact (abs_add_le _ _).trans (add_le_add (abs_cutVal_le m f A) (abs_cutVal_le m g A))

private theorem arithCutNorm_le_expect_abs_aux (m : ℕ) (f : G → ℝ) :
    arithCutNorm m f ≤ 𝔼 x : G, |f x| := by
  rw [arithCutNorm_le_iff']
  intro A
  rw [cutVal_eq]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (indConv_nonneg A z)]
  exact mul_le_of_le_one_right (abs_nonneg _) (indConv_le_one A z)

/-- The final chain of inequalities of Conlon–Fox–Zhao, Section 5. -/
private theorem chain_contra (P : Polynomial ℝ) {δ η R ε' : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hηδ : 4 * η ≤ δ / (1 + δ))
    (hP : ∀ y ∈ Set.Icc (-δ⁻¹) δ⁻¹, |P.eval y - max y 0| < η) (hR : 0 ≤ R)
    (hε'1 : ε' ≤ 1) (hRε : R * ε' ≤ η) (ν f ψ : G → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hf : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x) (hcut : arithCutNorm m (ν - 1) ≤ ε')
    (hbd : ∀ x, |ψ x| ≤ δ⁻¹) (hK1 : pair ψ (fun x => if 0 < ψ x then 1 + δ else 0) < 1)
    (hf1 : 1 < pair ψ f)
    (hpoly : |pair (fun x => P.eval (ψ x)) (ν - 1)| ≤ R * arithCutNorm m (ν - 1)) : False := by
  have hq : ∀ x, max (ψ x) 0 ≤ P.eval (ψ x) + η ∧ P.eval (ψ x) ≤ max (ψ x) 0 + η := fun x => by
    have := abs_lt.1 (hP (ψ x) (abs_le.1 (hbd x)))
    constructor <;> linarith [this.1, this.2]
  rw [pair_apply] at hK1 hf1 hpoly
  have hpos : 𝔼 x, max (ψ x) 0 < (1 + δ)⁻¹ := by
    have e : 𝔼 x, (if 0 < ψ x then 1 + δ else 0) * ψ x = (1 + δ) * 𝔼 x, max (ψ x) 0 := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      split_ifs with h
      · rw [max_eq_left h.le]
      · rw [max_eq_right (not_lt.1 h)]
        ring
    rw [e] at hK1
    calc 𝔼 x, max (ψ x) 0 = (1 + δ)⁻¹ * ((1 + δ) * 𝔼 x, max (ψ x) 0) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ < (1 + δ)⁻¹ * 1 := by gcongr
      _ = (1 + δ)⁻¹ := mul_one _
  have h1 : 𝔼 x, f x * ψ x ≤ 𝔼 x, ν x * (P.eval (ψ x) + η) :=
    Finset.expect_le_expect fun x _ =>
      calc f x * ψ x ≤ f x * max (ψ x) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hf x)
        _ ≤ ν x * max (ψ x) 0 := mul_le_mul_of_nonneg_right (hfν x) (le_max_right _ _)
        _ ≤ ν x * (P.eval (ψ x) + η) := mul_le_mul_of_nonneg_left (hq x).1 (hν x)
  have h2 : 𝔼 x, ν x * (P.eval (ψ x) + η) =
      𝔼 x, P.eval (ψ x) + 𝔼 x, (ν - 1) x * P.eval (ψ x) + η * 𝔼 x, ν x := by
    rw [Finset.mul_expect, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  have h3 : 𝔼 x, P.eval (ψ x) ≤ 𝔼 x, max (ψ x) 0 + η :=
    calc 𝔼 x, P.eval (ψ x) ≤ 𝔼 x, (max (ψ x) 0 + η) :=
          Finset.expect_le_expect fun x _ => (hq x).2
      _ = _ := by rw [Finset.expect_add_distrib, Fintype.expect_const]
  have h4 : |𝔼 x, (ν - 1) x * P.eval (ψ x)| ≤ η :=
    hpoly.trans ((mul_le_mul_of_nonneg_left hcut hR).trans hRε)
  have h5 : 𝔼 x, ν x ≤ 1 + ε' := by
    have e : 𝔼 x, (ν - 1) x = 𝔼 x, ν x - 1 := by
      simp only [Pi.sub_apply, Pi.one_apply]
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    have := (abs_expect_le_aux m (ν - 1)).trans hcut
    rw [e] at this
    linarith [(abs_le.1 this).2]
  have h6 : η * 𝔼 x, ν x ≤ η * 2 := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have h7 : (1 + δ)⁻¹ + δ / (1 + δ) = 1 := by
    rw [inv_eq_one_div, ← add_div, div_self (by positivity)]
  linarith [(abs_le.1 h4).2]

private theorem dense_model_aux (P : Polynomial ℝ) {δ η ε' : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hηδ : 4 * η ≤ δ / (1 + δ))
    (hP : ∀ y ∈ Set.Icc (-δ⁻¹) δ⁻¹, |P.eval y - max y 0| < η) (hε'1 : ε' ≤ 1)
    (hRε : (∑ i ∈ range (P.natDegree + 1), |P.coeff i| * δ⁻¹ ^ i) * ε' ≤ η)
    (ν f : G → ℝ) (hν : ∀ x, 0 ≤ ν x) (hf : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x)
    (hcut : arithCutNorm m (ν - 1) ≤ ε') :
    ∃ g : G → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ arithCutNorm m (f - g) ≤ δ + δ := by
  set K₁ : Set (G → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (1 + δ) with hK₁
  set K₂ : Set (G → ℝ) := {h | arithCutNorm m h ≤ δ} with hK₂
  have hK₂eq : K₂ = ⋂ A : Fin (m + 1) → Finset (Fin m → G),
      {h | |pair (indConv A) h| ≤ δ} := by
    ext h
    simp only [hK₂, Set.mem_ofPred_eq, Set.mem_iInter, arithCutNorm_le_iff', cutVal_eq_pair]
  have hK₁c : IsCompact K₁ := isCompact_univ_pi fun _ => isCompact_Icc
  have hK₁v : Convex ℝ K₁ := convex_pi fun _ _ => convex_Icc _ _
  have hK₂c : IsClosed K₂ := by
    rw [hK₂eq]
    exact isClosed_iInter fun A => isClosed_le
      (continuous_abs.comp (LinearMap.continuous_of_finiteDimensional _)) continuous_const
  have hK₂v : Convex ℝ K₂ := by
    rw [hK₂eq]
    exact convex_iInter fun A => convex_abs_le _ _
  have h0K₁ : (0 : G → ℝ) ∈ K₁ := Set.mem_univ_pi.2 fun _ => ⟨le_rfl, by simp; linarith⟩
  have h0K₂ : (0 : G → ℝ) ∈ K₂ := by
    change arithCutNorm m 0 ≤ δ
    rw [arithCutNorm_le_iff']
    intro A
    rw [cutVal_eq_pair, map_zero, abs_zero]
    exact hδ.le
  have hfK : f ∈ K₁ + K₂ := by
    by_contra hfK
    obtain ⟨φ, u, hK, hu⟩ := separate (hK₁v.add hK₂v) (hK₂c.add_left_of_isCompact hK₁c) hfK
    have hu0 : 0 < u := by
      have h00 := Set.add_mem_add h0K₁ h0K₂
      rw [zero_add] at h00
      have := hK 0 h00
      rwa [map_zero] at this
    have hψK : ∀ a ∈ K₁ + K₂, pair (u⁻¹ • φ) a < 1 := fun a ha => by
      rw [pair_smul_left, inv_mul_lt_iff₀ hu0, mul_one]
      exact hK a ha
    have hψf : 1 < pair (u⁻¹ • φ) f := by
      rw [pair_smul_left, lt_inv_mul_iff₀ hu0, mul_one]
      exact hu
    have hψK₂ : ∀ h : G → ℝ, arithCutNorm m h ≤ δ → pair (u⁻¹ • φ) h ≤ 1 := fun h hh => by
      have hmem := Set.add_mem_add h0K₁ (show h ∈ K₂ from hh)
      rw [zero_add] at hmem
      exact (hψK h hmem).le
    have hstar := smul_mem_bstar hδ _ hψK₂
    have hbd : ∀ x, |(u⁻¹ • φ) x| ≤ δ⁻¹ := fun x => by
      have h1 := abs_le_one_of_mem hstar x
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ] at h1
      calc |(u⁻¹ • φ) x| = δ⁻¹ * (δ * |(u⁻¹ • φ) x|) := by
            rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
        _ ≤ δ⁻¹ * 1 := by gcongr
        _ = δ⁻¹ := mul_one _
    have hK1 : pair (u⁻¹ • φ) (fun x => if 0 < (u⁻¹ • φ) x then 1 + δ else 0) < 1 := by
      refine hψK _ ?_
      have hg : (fun x => if 0 < (u⁻¹ • φ) x then 1 + δ else 0) ∈ K₁ :=
        Set.mem_univ_pi.2 fun x => by
          split_ifs
          · exact ⟨by linarith, le_rfl⟩
          · exact ⟨le_rfl, by linarith⟩
      have hmem := Set.add_mem_add hg h0K₂
      rwa [add_zero] at hmem
    have hR : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * δ⁻¹ ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    exact chain_contra P hδ hη hηδ hP hR hε'1 hRε ν f _ hν hf hfν hcut hbd hK1 hψf
      (poly_bound P hδ _ hstar (ν - 1))
  obtain ⟨g₀, hg₀, h, hh, rfl⟩ := Set.mem_add.1 hfK
  have hg₀' : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ 1 + δ := fun x => Set.mem_univ_pi.1 hg₀ x
  have hc : (1 + δ) * (1 + δ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hgle : ∀ x, (1 + δ)⁻¹ * g₀ x ≤ 1 := fun x =>
    calc (1 + δ)⁻¹ * g₀ x ≤ (1 + δ)⁻¹ * (1 + δ) := by gcongr; exact (hg₀' x).2
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨(1 + δ)⁻¹ • g₀, fun x => ?_, fun x => hgle x, ?_⟩
  · exact mul_nonneg (by positivity) (hg₀' x).1
  · have e : g₀ + h - (1 + δ)⁻¹ • g₀ = h + (g₀ - (1 + δ)⁻¹ • g₀) := by abel
    rw [e]
    refine (arithCutNorm_add_le_aux m _ _).trans (add_le_add hh ?_)
    refine (arithCutNorm_le_expect_abs_aux m _).trans
      (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
    have e2 : g₀ x - (1 + δ)⁻¹ * g₀ x = δ * ((1 + δ)⁻¹ * g₀ x) := by
      linear_combination (-(g₀ x)) * hc
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e2,
      abs_of_nonneg (mul_nonneg hδ.le (mul_nonneg (by positivity) (hg₀' x).1))]
    calc δ * ((1 + δ)⁻¹ * g₀ x) ≤ δ * 1 := by gcongr; exact hgle x
      _ = δ := mul_one _

end Aux

/-- The arithmetic cut norm is nonnegative. -/
public theorem arithCutNorm_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [DecidableEq G] (m : ℕ) (f : G → ℝ) : 0 ≤ arithCutNorm m f :=
  (abs_nonneg _).trans (abs_cutVal_le m f fun _ => ∅)

/-- The arithmetic cut norm is at most `c` exactly when every cut statistic is. -/
public theorem arithCutNorm_le_iff {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [DecidableEq G] (m : ℕ) (f : G → ℝ) {c : ℝ} :
    arithCutNorm m f ≤ c ↔ ∀ A : Fin (m + 1) → Finset (Fin m → G),
      |𝔼 x : Fin (m + 1) → G,
        f (∑ j, x j) * ∏ i : Fin (m + 1), if (x ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0| ≤ c :=
  arithCutNorm_le_iff' m f

/-- The arithmetic cut norm dominates the absolute value of the mean (take every `A i` to be the
whole of `G^m`). -/
public theorem abs_expect_le_arithCutNorm {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [DecidableEq G] (m : ℕ) (f : G → ℝ) : |𝔼 x : G, f x| ≤ arithCutNorm m f :=
  abs_expect_le_aux m f

/-- The triangle inequality for the arithmetic cut norm. -/
public theorem arithCutNorm_add_le {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [DecidableEq G] (m : ℕ) (f g : G → ℝ) :
    arithCutNorm m (f + g) ≤ arithCutNorm m f + arithCutNorm m g :=
  arithCutNorm_add_le_aux m f g

/-- The arithmetic cut norm is at most the `L¹` norm. -/
public theorem arithCutNorm_le_expect_abs {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [DecidableEq G] (m : ℕ) (f : G → ℝ) : arithCutNorm m f ≤ 𝔼 x : G, |f x| :=
  arithCutNorm_le_expect_abs_aux m f

/-- **Dense model theorem** (Conlon–Fox–Zhao, Theorem 5.1; Gowers 2010, Reingold–Trevisan–
Tulsiani–Vadhan 2008, Zhao 2014). For every `ε > 0` there is `ε' > 0` such that, on any finite
abelian group `G`, if `0 ≤ f ≤ ν` and `‖ν - 1‖ ≤ ε'` in the arithmetic cut norm, then some
`g : G → [0, 1]` satisfies `‖f - g‖ ≤ ε` in the same norm. -/
public theorem dense_model_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' > 0, ∀ {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] [DecidableEq G]
      (m : ℕ) (ν f : G → ℝ),
      (∀ x, 0 ≤ ν x) → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ ν x) →
      arithCutNorm m (ν - 1) ≤ ε' →
      ∃ g : G → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ arithCutNorm m (f - g) ≤ ε := by
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set η : ℝ := δ / (4 * (1 + δ)) with hηdef
  have hη : 0 < η := by positivity
  have hηδ : 4 * η ≤ δ / (1 + δ) := by
    rw [hηdef, ← mul_div_assoc, mul_div_mul_left δ (1 + δ) four_ne_zero]
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-δ⁻¹) δ⁻¹ (fun y => max y 0)
    (continuous_id.max continuous_const).continuousOn η hη
  set R : ℝ := ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * δ⁻¹ ^ i with hRdef
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨min 1 (η / (R + 1)), by positivity, ?_⟩
  intro G _ _ _ _ m ν f hν hf hfν hcut
  have hRε : R * min 1 (η / (R + 1)) ≤ η :=
    calc R * min 1 (η / (R + 1)) ≤ (R + 1) * (η / (R + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = η := by field_simp
  obtain ⟨g, hg0, hg1, hg⟩ := dense_model_aux P hδ hη hηδ hP (min_le_left _ _) hRε ν f hν hf
    hfν hcut
  exact ⟨g, hg0, hg1, by rwa [hδdef, add_halves] at hg⟩

end MathlibExt.Combinatorics.Additive.DenseModel
