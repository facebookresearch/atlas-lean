/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Additive.DenseModel
public import MathlibExt.Combinatorics.Additive.RelativeSimplexCounting

import MathlibExt.Combinatorics.Additive.Varnavides
import Mathlib.Tactic

/-!
# The relative Szemerédi theorem on `ZMod N`

This file proves the relative Szemerédi theorem on `ZMod N` (Conlon–Fox–Zhao, Theorem 4.3): if a
weight `ν` satisfies the `(m + 2)`-linear forms condition with a small enough error, and
`0 ≤ f ≤ ν` has mean at least `δ`, then `f` has a positive density of `(m + 2)`-term arithmetic
progressions, uniformly in `N` once `N` is large and coprime to `(m + 1)!`.

Following Section 7 of Conlon–Fox–Zhao, we encode `(m + 2)`-term progressions as simplices in an
`(m + 2)`-partite `(m + 1)`-uniform weighted hypergraph on `ZMod N` built along the linear forms
`apLinearForm`, and combine three ingredients:

* the weighted Szemerédi theorem (`Varnavides.weighted_szemeredi`);
* the dense model theorem (`DenseModel.dense_model_theorem`);
* the relative simplex counting lemma (`RelativeSimplexCounting.relative_simplex_counting`) with
  Lemma 6.3 (`RelativeSimplexCounting.faceCutNorm_sub_one_pow_le`).

## Main declarations

* `apLinearForm`, `apHypergraph`: the linear forms and the weighted hypergraph of Section 4.
* `IsArithLinearFormsPseudorandom`: the linear forms condition on `ZMod N` (Definition 4.2).
* `faceCutNorm_apHypergraph`: the face cut norm of `apHypergraph f j` is the arithmetic cut norm
  of `f` when `N` is coprime to `(m + 1)!` (Eqs. (20)–(21)).
* `expect_prod_apHypergraph_eq`: the simplex density of `apHypergraph f` is the progression
  density of `f`.
* `relative_szemeredi`: Theorem 4.3.

## References

* D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014), 257–291, arXiv:1403.2957v2.
* D. Conlon, J. Fox and Y. Zhao, *A relative Szemerédi theorem*, Geom. Funct. Anal. 25 (2015),
  arXiv:1305.5440.
* B. Green and T. Tao, *The primes contain arbitrarily long arithmetic progressions*, Ann. of
  Math. 167 (2008).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MathlibExt.Combinatorics.Additive.RelativeSzemeredi

/-- The linear form `ψ_j(x_{-j}) = ∑_{i : Fin (m + 1)} ((j : ℤ) - (j.succAbove i : ℤ)) * x i`
on `ZMod N`, embedding `(m + 2)`-term arithmetic progressions as simplices in an
`(m + 2)`-partite `(m + 1)`-uniform hypergraph (Conlon–Fox–Zhao, Section 4). -/
public def apLinearForm {m N : ℕ} (j : Fin (m + 2)) (x : Fin (m + 1) → ZMod N) : ZMod N :=
  ∑ i : Fin (m + 1), (((j : ℤ) - (j.succAbove i : ℤ) : ℤ) : ZMod N) * x i

/-- The `(m + 2)`-partite `(m + 1)`-uniform weighted hypergraph on `ZMod N` induced by a weight
function `f : ZMod N → ℝ` along the arithmetic-progression linear forms `apLinearForm`. -/
public def apHypergraph {m N : ℕ} (f : ZMod N → ℝ) (j : Fin (m + 2))
    (y : RelativeSimplexCounting.Face (fun _ : Fin (m + 2) => ZMod N) j) : ℝ :=
  f (apLinearForm j y)

/-- The `(m + 2)`-linear forms pseudorandomness condition on `ZMod N` with error `η`
(Conlon–Fox–Zhao, Definition 4.2): `apHypergraph ν` satisfies `IsLinearFormsPseudorandom`
with parameter `η`. -/
public def IsArithLinearFormsPseudorandom {m N : ℕ} [NeZero N]
    (ν : ZMod N → ℝ) (η : ℝ) : Prop :=
  RelativeSimplexCounting.IsLinearFormsPseudorandom (apHypergraph (m := m) ν) η

/-! ### The cut norm of `apHypergraph` -/

/-- The coefficients `j - j.succAbove i` of `apLinearForm j` are units of `ZMod N` when `N` is
coprime to `(m + 1)!`: they are nonzero integers of absolute value at most `m + 1`. -/
private theorem isUnit_apCoeff {m N : ℕ} (hcop : Nat.Coprime N (m + 1).factorial)
    (j : Fin (m + 2)) (i : Fin (m + 1)) :
    IsUnit ((((j : ℤ) - (j.succAbove i : ℤ) : ℤ) : ZMod N)) := by
  have key : ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ m + 1 → IsUnit ((d : ℤ) : ZMod N) := by
    intro d hd hle
    have hdvd : d.natAbs ∣ (m + 1).factorial :=
      Nat.dvd_factorial (Int.natAbs_pos.mpr hd) hle
    have hu : IsUnit ((d.natAbs : ℕ) : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.coprime_dvd_right hdvd hcop).symm
    rcases Int.natAbs_eq d with h | h
    · rw [h, Int.cast_natCast]
      exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast]
      exact hu.neg
  have hne := Fin.succAbove_ne j i
  have h1 := j.isLt
  have h2 := (j.succAbove i).isLt
  refine key _ ?_ (by omega)
  intro h
  exact hne (Fin.ext (by omega))

/-- Rescaling every coordinate of a face point by the coefficients of `apLinearForm j`. -/
private def scale {m N : ℕ} (j : Fin (m + 2)) (y : Fin (m + 1) → ZMod N) :
    Fin (m + 1) → ZMod N :=
  fun i => (((j : ℤ) - (j.succAbove i : ℤ) : ℤ) : ZMod N) * y i

/-- Rescaling a point of the sub-face omitting the `i`-th coordinate of the face opposite `j`. -/
private def subScale {m N : ℕ} (j : Fin (m + 2)) (i : Fin (m + 1)) (z : Fin m → ZMod N) :
    Fin m → ZMod N :=
  fun p => (((j : ℤ) - (j.succAbove (i.succAbove p) : ℤ) : ℤ) : ZMod N) * z p

private theorem scale_bijective {m N : ℕ} [NeZero N] (hcop : Nat.Coprime N (m + 1).factorial)
    (j : Fin (m + 2)) : Function.Bijective (scale (N := N) j) :=
  Finite.injective_iff_bijective.mp fun _ _ h => funext fun i =>
    (isUnit_apCoeff hcop j i).mul_left_cancel (congrFun h i)

private theorem subScale_injective {m N : ℕ} (hcop : Nat.Coprime N (m + 1).factorial)
    (j : Fin (m + 2)) (i : Fin (m + 1)) : Function.Injective (subScale (N := N) j i) :=
  fun _ _ h => funext fun p =>
    (isUnit_apCoeff hcop j (i.succAbove p)).mul_left_cancel (congrFun h p)

/-- A cut statistic of `apHypergraph f j` equals a cut statistic of `f` along `x ↦ ∑ x`, for set
families matched by `subScale`. -/
private theorem face_stat_eq {m N : ℕ} [NeZero N] (hcop : Nat.Coprime N (m + 1).factorial)
    (f : ZMod N → ℝ) (j : Fin (m + 2)) (A A' : Fin (m + 1) → Finset (Fin m → ZMod N))
    (hA : ∀ i z, z ∈ A' i ↔ subScale j i z ∈ A i) :
    (𝔼 y : RelativeSimplexCounting.Face (fun _ : Fin (m + 2) => ZMod N) j,
        apHypergraph (m := m) f j y * ∏ i : Fin (m + 1),
          if (fun p => y (i.succAbove p)) ∈ A' i then (1 : ℝ) else 0) =
      𝔼 x : Fin (m + 1) → ZMod N,
        f (∑ l, x l) * ∏ i : Fin (m + 1), if (x ∘ i.succAbove) ∈ A i then (1 : ℝ) else 0 := by
  refine Fintype.expect_bijective (scale j) (scale_bijective hcop j) _ _ fun y => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [hA]
  rfl

/-- The face cut norm of `apHypergraph f j` is the arithmetic cut norm of `f` (Conlon–Fox–Zhao,
Eqs. (20)–(21)): when `N` is coprime to `(m + 1)!`, rescaling each coordinate by a unit turns
`apLinearForm j` into `x ↦ ∑ x` and matches the two families of cut statistics. -/
public theorem faceCutNorm_apHypergraph {m N : ℕ} [NeZero N]
    (hcop : Nat.Coprime N (m + 1).factorial) (f : ZMod N → ℝ) (j : Fin (m + 2)) :
    RelativeSimplexCounting.faceCutNorm (apHypergraph (m := m) f j) =
      DenseModel.arithCutNorm m f := by
  apply le_antisymm
  · refine (RelativeSimplexCounting.faceCutNorm_le_iff _).mpr fun A' => ?_
    have hrefl := (DenseModel.arithCutNorm_le_iff m f).mp le_rfl
    refine (congrArg abs (face_stat_eq hcop f j (fun i => (A' i).image (subScale j i)) A'
      fun i z => ?_)).le.trans (hrefl _)
    refine ⟨fun hz => Finset.mem_image_of_mem _ hz, fun hz => ?_⟩
    obtain ⟨z', hz', hzz⟩ := Finset.mem_image.mp hz
    rwa [← subScale_injective hcop j i hzz]
  · refine (DenseModel.arithCutNorm_le_iff m f).mpr fun A => ?_
    refine (congrArg abs (face_stat_eq hcop f j A
      (fun i => Finset.univ.filter fun z => subScale j i z ∈ A i) fun i z => ?_)).symm.le.trans
      (RelativeSimplexCounting.abs_le_faceCutNorm (X := fun _ : Fin (m + 2) => ZMod N) (j := j)
        (apHypergraph f j) _)
    simp

/-! ### Simplex density versus progression density -/

/-- On the projection of a vertex tuple `x`, the linear form `apLinearForm j` is the `j`-th term
of a progression with first term `-∑ l, l * x_l` and common difference `∑ l, x_l`. -/
private theorem apLinearForm_removeNth {m N : ℕ} (x : Fin (m + 2) → ZMod N) (j : Fin (m + 2)) :
    apLinearForm j (Fin.removeNth j x) =
      -(∑ l : Fin (m + 2), ((l : ℕ) : ZMod N) * x l) + (j : ℕ) • ∑ l : Fin (m + 2), x l := by
  calc apLinearForm j (Fin.removeNth j x)
      = ∑ l : Fin (m + 2), (((j : ℤ) - (l : ℤ) : ℤ) : ZMod N) * x l := by
        rw [Fin.sum_univ_succAbove _ j]
        simp [apLinearForm, Fin.removeNth_apply]
    _ = _ := by
        rw [nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring

/-- Coordinates `(a, d, x_2, …, x_{m+1})` on `(ZMod N)^{m+2}`, where `a = -∑ l, l * x_l` and
`d = ∑ l, x_l` are the first term and the common difference of the progression of
`apLinearForm_removeNth`. -/
private def apEquiv {m N : ℕ} :
    (Fin (m + 2) → ZMod N) ≃ (ZMod N × ZMod N) × (Fin m → ZMod N) where
  toFun x := ((-(∑ l : Fin (m + 2), ((l : ℕ) : ZMod N) * x l), ∑ l : Fin (m + 2), x l),
    fun p => x p.succ.succ)
  invFun q :=
    let x₁ : ZMod N := -(q.1.1 + ∑ p : Fin m, ((p.succ.succ : ℕ) : ZMod N) * q.2 p)
    Fin.cons (q.1.2 - x₁ - ∑ p : Fin m, q.2 p) (Fin.cons x₁ q.2)
  left_inv x := by
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [Fin.sum_univ_succ]
      ring
    · refine Fin.cases ?_ (fun p => ?_) l
      · simp [Fin.sum_univ_succ]
      · simp
  right_inv q := by
    obtain ⟨⟨a, d⟩, r⟩ := q
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Prod.mk.injEq, and_true]
    constructor
    · simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        zero_add, zero_mul, one_mul]
      ring
    · ring

/-- The simplex density of `apHypergraph f` is the density of `(m + 2)`-term arithmetic
progressions weighted by `f` (Conlon–Fox–Zhao, p. 17). -/
public theorem expect_prod_apHypergraph_eq {m N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    (𝔼 x : Fin (m + 2) → ZMod N, ∏ j : Fin (m + 2),
        apHypergraph (m := m) f j (Fin.removeNth j x)) =
      𝔼 a : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin (m + 2), f (a + (j : ℕ) • d) := by
  set F : ZMod N × ZMod N → ℝ := fun p => ∏ j : Fin (m + 2), f (p.1 + (j : ℕ) • p.2) with hF
  calc (𝔼 x : Fin (m + 2) → ZMod N, ∏ j : Fin (m + 2),
        apHypergraph (m := m) f j (Fin.removeNth j x))
      = 𝔼 x : Fin (m + 2) → ZMod N, F (apEquiv x).1 := by
        refine Finset.expect_congr rfl fun x _ => ?_
        simp only [apHypergraph, apLinearForm_removeNth, hF, apEquiv, Equiv.coe_fn_mk]
    _ = 𝔼 q : (ZMod N × ZMod N) × (Fin m → ZMod N), F q.1 :=
        Fintype.expect_equiv apEquiv _ _ fun _ => rfl
    _ = 𝔼 p : ZMod N × ZMod N, F p := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp
    _ = 𝔼 a : ZMod N, 𝔼 d : ZMod N, F (a, d) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]

/-! ### The relative Szemerédi theorem -/

/-- **Relative Szemerédi theorem on `ZMod N`** (Conlon–Fox–Zhao, Theorem 4.3; Green–Tao 2008).
For every `m` and `δ > 0` there are `c > 0`, `η > 0` and `N₀` such that for every `N ≥ N₀`
coprime to `(m + 1)!`, if `ν` satisfies the `(m + 2)`-linear forms condition with error `η` and
`0 ≤ f ≤ ν` has mean at least `δ`, then the density of `(m + 2)`-term progressions weighted by `f`
is at least `c`.

Proof (Section 7): the dense model theorem replaces `f` by `g : ZMod N → [0, 1]` close to it in
the arithmetic cut norm; the relative simplex counting lemma, through `faceCutNorm_apHypergraph`
and `expect_prod_apHypergraph_eq`, transfers the progression count of `g` given by the weighted
Szemerédi theorem back to `f`. -/
public theorem relative_szemeredi (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      Nat.Coprime N (m + 1).factorial →
      ∀ ν f : ZMod N → ℝ,
        IsArithLinearFormsPseudorandom (m := m) ν η →
        (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
        δ ≤ 𝔼 x, f x →
        c ≤ 𝔼 a : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin (m + 2), f (a + (j : ℕ) • d) := by
  obtain ⟨c₀, hc₀, N₀, hW⟩ := Varnavides.weighted_szemeredi (m + 2) (by omega) (δ / 2)
    (by positivity)
  obtain ⟨η₁, hη₁, δc, hδc, hC⟩ :=
    RelativeSimplexCounting.relative_simplex_counting m (c₀ / 2) (by positivity)
  set εc : ℝ := min δc (δ / 2) with hεc
  have hεc0 : 0 < εc := lt_min hδc (by positivity)
  obtain ⟨ε', hε', hD⟩ := DenseModel.dense_model_theorem εc hεc0
  set K : ℕ := 2 ^ (m + 1) with hK
  have hK0 : K ≠ 0 := by positivity
  set η : ℝ := min η₁ (ε' ^ K / (2 ^ K : ℝ)) with hη
  have hη0 : 0 < η := lt_min hη₁ (by positivity)
  refine ⟨c₀ / 2, by positivity, η, hη0, N₀, ?_⟩
  intro N _ hN hcop ν f hν hf hfδ
  -- `ν - 1` is small in the arithmetic cut norm (Lemma 6.3).
  have hcutν : DenseModel.arithCutNorm m (ν - 1) ≤ ε' := by
    have h63 := RelativeSimplexCounting.faceCutNorm_sub_one_pow_le hν hη0.le 0
    have heq : (fun y => apHypergraph (m := m) ν 0 y - 1) = apHypergraph (m := m) (ν - 1) 0 :=
      rfl
    rw [heq, faceCutNorm_apHypergraph hcop] at h63
    refine le_of_pow_le_pow_left₀ hK0 hε'.le (h63.trans ?_)
    calc (2 ^ K : ℝ) * η ≤ 2 ^ K * (ε' ^ K / 2 ^ K) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε' ^ K := mul_div_cancel₀ _ (by positivity)
  -- The dense model.
  obtain ⟨g, hg0, hg1, hfg⟩ := hD m ν f (fun x => (hf x).1.trans (hf x).2) (fun x => (hf x).1)
    (fun x => (hf x).2) hcutν
  have hgδ : δ / 2 ≤ 𝔼 x, g x := by
    have h := DenseModel.abs_expect_le_arithCutNorm m (f - g)
    simp only [Pi.sub_apply, Finset.expect_sub_distrib] at h
    have h' := (abs_le.mp (h.trans (hfg.trans (min_le_right _ _)))).2
    linarith
  -- Relative simplex counting.
  have hcount := hC (X := fun _ : Fin (m + 2) => ZMod N) (apHypergraph (m := m) ν)
    (apHypergraph (m := m) f) (apHypergraph (m := m) g)
    ⟨hν.1, fun e => (hν.2 e).trans (min_le_left _ _)⟩
    (fun j y => hf _) (fun j y => ⟨hg0 _, hg1 _⟩) fun j => by
      have heq : (fun y => apHypergraph (m := m) f j y - apHypergraph (m := m) g j y) =
          apHypergraph (m := m) (f - g) j := rfl
      rw [heq, faceCutNorm_apHypergraph hcop]
      exact hfg.trans (min_le_left _ _)
  rw [expect_prod_apHypergraph_eq, expect_prod_apHypergraph_eq] at hcount
  have hWg := hW N hN g hg0 hg1 hgδ
  have h' := (abs_le.mp hcount).1
  linarith

end MathlibExt.Combinatorics.Additive.RelativeSzemeredi
