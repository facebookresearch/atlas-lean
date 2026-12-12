/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# The class of the dyadic prime in the cubic field of discriminant −4027

## References

* J. S. Milne, *Algebraic Number Theory*, Examples 3.48, 4.7 and 5.14.

The index–discriminant comparison, Artin unit argument and sixth-power identity below
reproduce the earlier ATLAS treatments as private inputs. The class-group computation
starts with the norm relations and residue tests following those inputs.
-/

open Module Polynomial NumberField
open scoped IntermediateField


private theorem Algebra.discr_eq_index_sq_mul {B ι : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ B) (N : Submodule ℤ B) (c : Basis ι ℤ N) :
    Algebra.discr ℤ (fun i ↦ (c i : B)) =
      (N.toAddSubgroup.index : ℤ) ^ 2 * Algebra.discr ℤ b := by
  let v : ι → B := fun i ↦ c i
  have h : N.toAddSubgroup.index = (b.det v).natAbs :=
    AddSubgroup.index_eq_natAbs_det b N.toAddSubgroup c
  rw [h, Int.natCast_natAbs, sq_abs, Basis.det_apply]
  change Algebra.discr ℤ v = _
  conv_lhs => rw [← b.toMatrix_map_vecMul v]
  exact Algebra.discr_of_matrix_vecMul b _


private theorem discr_as_resultant {R : Type*} [CommRing R] {f : R[X]} (hm : f.Monic)
    (hd : 0 < f.degree) : f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      f.resultant f.derivative f.natDegree (f.natDegree - 1) := by
  rw [resultant_deriv hd, hm.leadingCoeff, mul_one, ← mul_assoc, ← mul_pow]
  simp

private theorem map_monic_discr {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    φ f.discr = (f.map φ).discr := by
  rw [discr_as_resultant hm (natDegree_pos_iff_degree_pos.mp hd),
    discr_as_resultant (hm.map φ) (natDegree_pos_iff_degree_pos.mp (by rwa [hm.natDegree_map])),
    hm.natDegree_map, derivative_map, resultant_map_map, map_mul, map_pow, map_neg, map_one]

private theorem discr_minpoly_powerBasis {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    (minpoly F pb.gen).discr = Algebra.discr F pb.basis := by
  classical
  let E := AlgebraicClosure F
  let p := minpoly F pb.gen
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hd : 0 < p.natDegree := minpoly.natDegree_pos pb.isIntegral_gen
  have hn : p.natDegree = finrank F L := pb.natDegree_minpoly.trans pb.finrank.symm
  rw [discr_as_resultant hm (natDegree_pos_iff_degree_pos.mp hd), Algebra.discr_powerBasis_eq_norm,
    ← hn]
  congr 1
  apply (algebraMap F E).injective
  rw [← resultant_map_map, Algebra.norm_eq_prod_embeddings _ E,
    ← hm.natDegree_map (algebraMap F E)]
  rw [resultant_eq_prod_eval _ _ _ (by
    simpa only [natDegree_map] using p.natDegree_derivative_le) (IsAlgClosed.splits _),
    (hm.map _).leadingCoeff, one_pow, one_mul]
  let g := p.derivative.map (algebraMap F E)
  change ((p.aroots E).map g.eval).prod = ∏ σ : L →ₐ[F] E, σ (aeval pb.gen p.derivative)
  rw [Fintype.prod_equiv pb.liftEquiv' _ (fun r ↦ g.eval r.1) (by
    intro σ; simp [g, eval_map_algebraMap, aeval_algHom_apply])]
  rw [Finset.prod_mem_multiset _ _ g.eval (fun _ ↦ rfl), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots
      (Separable.map (Algebra.IsSeparable.isSeparable F pb.gen)))]

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]


private theorem discr_minpoly_eq_index_sq_mul_discr (α : 𝓞 K) (hα : ℚ⟮(α : K)⟯ = ⊤) :
    (minpoly ℤ α).discr = ((Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup.index : ℤ) ^ 2 *
      discr K := by
  classical
  let A := Algebra.adjoin ℤ {α}
  let c := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := ℤ) α)
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (α : K))
    (IntermediateField.adjoin_eq_top_iff.mp hα)
  have hmin : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ b.gen := by
    rw [PowerBasis.ofAdjoinEqTop_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ α.isIntegral_coe]
    congr 1
    exact α.minpoly_coe.symm
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) α)
  have hc : c.dim = b.dim := by
    rw [← b.natDegree_minpoly, ← hmin, hm.natDegree_map]; rfl
  let z := Module.finBasisOfFinrankEq ℤ (𝓞 K)
    ((RingOfIntegers.rank K).trans (b.finrank.trans hc.symm))
  rw [← discr_eq_discr K z, ← Algebra.discr_eq_index_sq_mul z A.toSubmodule c.basis]
  apply (Int.cast_injective (α := ℚ))
  change algebraMap ℤ ℚ _ = algebraMap ℤ ℚ _
  rw [map_monic_discr _ hm (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)), hmin,
    discr_minpoly_powerBasis, ← Algebra.discr_reindex ℚ b.basis (finCongr hc.symm)]
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Function.comp_apply,
    PowerBasis.basis_eq_pow, Matrix.map_apply, RingHom.mapMatrix_apply,
    Subalgebra.coe_pow, c, Algebra.adjoin.powerBasis'_gen, b, PowerBasis.ofAdjoinEqTop_gen]
  exact (Algebra.coe_trace_int (α ^ (i : ℕ) * α ^ (j : ℕ))).symm


private theorem adjoin_eq_top_of_squarefree_discr_minpoly (α : 𝓞 K) (hα : ℚ⟮(α : K)⟯ = ⊤)
    (hs : Squarefree (minpoly ℤ α).discr) : Algebra.adjoin ℤ {α} = ⊤ := by
  let H := (Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup
  have hu : IsUnit (H.index : ℤ) := hs _ <| by
    rw [discr_minpoly_eq_index_sq_mul_discr α hα, pow_two]
    exact dvd_mul_right _ _
  have hi : H.index = 1 := by simpa using Int.natAbs_of_isUnit hu
  have ht := AddSubgroup.index_eq_one.mp hi
  exact Algebra.eq_top_iff.mpr fun x ↦ show x ∈ H from ht ▸ AddSubgroup.mem_top x

end NumberField
namespace NumberField

open Module Polynomial
open scoped IntermediateField

-- After scaling the quadratic factor, the gap in Artin's estimate is a square plus
-- 4S(z²−1). Only |z| ≤ 1 needs an estimate for that square.
private lemma artin_ineq {S : ℝ} (hS : 1 < S) (z : ℝ) :
    (4 * S - z ^ 2) * (S + z + 1) ^ 2 < (4 * S + 24) * S ^ 2 := by
  let W := 4 * S - z * (S + 1) - z ^ 2
  suffices 0 < W ^ 2 + 4 * S * (z ^ 2 - 1) by dsimp [W] at this; linarith only [this]
  by_cases hz : 1 < z ^ 2
  · positivity
  let r := |z|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr2 : r ^ 2 = z ^ 2 := sq_abs z
  have hr1 : r ≤ 1 := by nlinarith
  have hzz : z * (S + 1) ≤ r * (S + 1) := mul_le_mul_of_nonneg_right (le_abs_self z) (by linarith)
  have hW : S * (4 - 3 * r) ≤ W := by
    dsimp [W]; nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hS.le),
      mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hlo : 0 ≤ S * (4 - 3 * r) := mul_nonneg (by linarith) (by linarith)
  have hW2 := (sq_le_sq₀ hlo
    (hlo.trans hW)).mpr hW
  have hmain : 4 < (4 - 3 * r) ^ 2 + 4 * r ^ 2 := by nlinarith [sq_nonneg (13 * r - 12)]
  nlinarith [mul_pos (by linarith : 0 < S) (sub_pos.mpr hmain),
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ S) (sub_nonneg.mpr hS.le)) (sq_nonneg (4 - 3 * r))]

private lemma cubic_bound (a b c x : ℝ) (hx : 1 < x) (hc : |c| = 1)
    (hr : x ^ 3 + a * x ^ 2 + b * x + c = 0) :
    let D := a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c
    D < 0 → -D < 4 * x ^ 3 + 24 := by
  intro D hneg
  let v := a + x
  let w := b + v * x
  have hcw : c = -w * x := by dsimp [w,v]; linarith only [hr]
  have hD : D = (v ^ 2 - 4 * w) * (x ^ 2 + v * x + w) ^ 2 := by
    dsimp [D]; rw [hcw]; dsimp [w,v]; ring
  have hw : 0 < w := by
    by_contra! hn
    exact hneg.not_ge (hD ▸ mul_nonneg (by nlinarith [sq_nonneg v]) (sq_nonneg _))
  have hcm : c = -1 := by
    rw [abs_of_neg (hcw ▸ by nlinarith [mul_pos hw (show 0 < x by linarith)])] at hc
    linarith
  have hw' : w = x⁻¹ := by field_simp; linarith
  rw [hD, hw']
  have h := artin_ineq (S := x ^ 3) (one_lt_pow₀ hx (by decide)) (x ^ 2 * v)
  field_simp
  apply lt_of_mul_lt_mul_left (a := x ^ 3)
  · nlinarith only [h]
  · positivity


private theorem abs_discr_lt_four_mul_unit_cube_add_twentyFour {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 3) (hd : discr K < 0) (σ : K →+* ℝ) (u : (𝓞 K)ˣ)
    (hu : 1 < σ (u : K)) : (|(discr K : ℝ)|) < 4 * σ (u : K) ^ 3 + 24 := by
  let θ : 𝓞 K := u
  have hunit := NumberField.Units.norm K u
  have hg : ℚ⟮(θ : K)⟯ = ⊤ := by
    have := IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (by rw [hK]; decide)
    refine (IsSimpleOrder.eq_bot_or_eq_top ℚ⟮(θ : K)⟯).resolve_left fun hbot ↦ ?_
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp <|
      hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ (θ : K)
    change |Algebra.norm ℚ (θ : K)| = 1 at hunit
    rw [← hq, Algebra.norm_algebraMap, hK, abs_pow] at hunit
    have hqr : (1 : ℚ) < q := by
      have hx : 1 < σ (algebraMap ℚ K q) := by rwa [hq]
      have : (1 : ℝ) < q := by simpa using hx
      exact_mod_cast this
    rw [abs_of_pos (zero_lt_one.trans hqr)] at hunit
    exact (one_lt_pow₀ hqr (by decide : 3 ≠ 0)).ne' hunit
  let P := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))
    (IntermediateField.adjoin_eq_top_iff.mp hg)
  let f := minpoly ℤ θ
  have hm : f.Monic := minpoly.monic θ.isIntegral
  have hmap : f.map (algebraMap ℤ ℚ) = minpoly ℚ P.gen :=
    (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral).symm
  have hdeg : f.natDegree = 3 := by
    rw [← hm.natDegree_map (algebraMap ℤ ℚ), hmap, P.natDegree_minpoly, ← P.finrank, hK]
  let x := σ (θ : K)
  have hx : 1 < x := hu
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly P
  have hc : |((f.coeff 0 : ℤ) : ℝ)| = 1 := by
    rw [← hmap, ← P.finrank, hK, coeff_map] at hnorm
    change |Algebra.norm ℚ P.gen| = 1 at hunit
    rw [hnorm] at hunit
    norm_num at hunit
    exact_mod_cast hunit
  have hroot : x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 = 0 := by
    have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (minpoly.aeval ℤ θ)
    change (σ.comp (algebraMap (𝓞 K) K)) (aeval θ f) = _ at h
    rw [aeval_eq_sum_range' (show f.natDegree < 4 by omega)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, zsmul_eq_mul,
      map_add, map_mul, map_intCast, map_pow, Int.cast_one, map_zero, mul_one, pow_one,
      show f.coeff 3 = 1 from hdeg ▸ hm.coeff_natDegree] at h
    rw [map_one (σ.comp (algebraMap (𝓞 K) K))] at h
    change (f.coeff 0 : ℝ) + f.coeff 1 * x + f.coeff 2 * x ^ 2 + 1 * x ^ 3 = 0 at h
    linarith only [h]
  let D := (f.discr : ℝ)
  let i := (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index
  have hidx : D = (i : ℝ) ^ 2 * (discr K : ℝ) := by
    dsimp only [D, i, f]
    exact_mod_cast discr_minpoly_eq_index_sq_mul_discr θ hg
  have hi : i ≠ 0 := by
    let A := (Algebra.adjoin ℤ {θ}).toSubmodule
    apply AddSubgroup.index_ne_zero_iff_finite.mpr
    change Finite ((𝓞 K) ⧸ A)
    apply (Submodule.finiteQuotient_iff _).mpr
    change finrank ℤ (Algebra.adjoin ℤ {θ}) = _
    rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim,
      RingOfIntegers.rank, hK]; exact hdeg
  have hn : D < 0 := hidx ▸ mul_neg_of_pos_of_neg (by positivity) (by exact_mod_cast hd)
  have he := Polynomial.discr_of_degree_eq_three (f := f) (by
    rw [degree_eq_natDegree hm.ne_zero, hdeg]; rfl)
  rw [show f.coeff 3 = 1 from hdeg ▸ hm.coeff_natDegree] at he
  have hd' := congrArg (Int.cast : ℤ → ℝ) he
  push_cast at hd'
  have hb := cubic_bound (f.coeff 2) (f.coeff 1) (f.coeff 0) x hx hc hroot
  change D = _ at hd'
  have H : -D < 4 * x ^ 3 + 24 := by rw [hd']; exact hb (hd' ▸ hn)
  have h1 : 1 ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  rw [abs_of_neg (show (discr K : ℝ) < 0 by exact_mod_cast hd)]
  change -(discr K : ℝ) < 4 * x ^ 3 + 24
  have hneg : 0 ≤ -(discr K : ℝ) := by exact_mod_cast (by omega : 0 ≤ -(discr K))
  nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) ^ 2 - 1 by nlinarith) hneg]

private lemma unit_group_of_gap {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    (b : (𝓞 K)ˣ) (hb : 10 < σ (b : K)) (hb' : σ (b : K) < 11)
    (hgap : ∀ y : (𝓞 K)ˣ, 1 < σ (y : K) → 10 < σ (y : K)) (u : (𝓞 K)ˣ) :
    ∃ m : ℤ, u = b ^ m ∨ u = -(b ^ m) := by
  let φ : (𝓞 K)ˣ →* ℝ := σ.toMonoidHom.comp
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom _))
  have hφ : Function.Injective φ := σ.injective.comp (NumberField.Units.coe_injective K)
  have hneg (v : (𝓞 K)ˣ) : φ (-v) = -φ v := by simp [φ]
  have hdiv (u v : (𝓞 K)ˣ) : φ (u / v) = φ u / φ v := by
    have hv : φ v ≠ 0 := (map_ne_zero σ).mpr (NumberField.Units.coe_ne_zero v)
    apply (eq_div_iff hv).mpr
    rw [← map_mul, div_mul_cancel]
  have hzpow (n : ℤ) : φ (b ^ n) = φ b ^ n := by
    change σ ((b ^ n : (𝓞 K)ˣ) : K) = _
    rw [NumberField.Units.coe_zpow, map_zpow₀]; rfl
  have hpos : 1 < φ b := by change 1 < σ (b : K); linarith
  have hgap' (v : (𝓞 K)ˣ) (h : 1 < |φ v|) : 10 < |φ v| := by
    rcases le_or_gt 0 (φ v) with h₀ | h₀
    · rw [abs_of_nonneg h₀] at *; exact hgap v h
    · rw [abs_of_neg h₀, ← hneg] at *; exact hgap (-v) h
  have hu : φ u ≠ 0 := (map_ne_zero σ).mpr (NumberField.Units.coe_ne_zero u)
  obtain ⟨m, hlo, hhi⟩ := exists_mem_Ico_zpow (abs_pos.mpr hu) hpos
  let r := u / b ^ m
  have hr : |φ r| = |φ u| / φ b ^ m := by
    rw [hdiv, abs_div, hzpow, abs_of_pos (zpow_pos (zero_lt_one.trans hpos) _)]
  have hmpos := zpow_pos (zero_lt_one.trans hpos) m
  have h₁ : 1 ≤ |φ r| := hr ▸ (one_le_div hmpos).2 hlo
  have h₂ : |φ r| < φ b := by
    rw [hr, div_lt_iff₀ hmpos, mul_comm, ← zpow_add_one₀ (zero_lt_one.trans hpos).ne']; exact hhi
  have he : |φ r| = 1 := by
    apply le_antisymm _ h₁
    by_contra! h
    have hlarge := hgap' r h
    have hratio : |φ (b / r)| = φ b / |φ r| := by
      rw [hdiv, abs_div, abs_of_pos (zero_lt_one.trans hpos)]
    have H := hgap' (b / r) (hratio ▸ (one_lt_div (by linarith)).2 h₂)
    rw [hratio, lt_div_iff₀ (by linarith)] at H
    change φ b < 11 at hb'
    linarith
  refine ⟨m, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq he with h | h
  · have h1 : r = 1 := hφ (h.trans (map_one _).symm)
    exact Or.inl (div_eq_one.mp h1)
  · have h1 : r = -1 := hφ (by rw [h, hneg, map_one])
    exact Or.inr (by simpa using (div_eq_iff_eq_mul.mp h1))

local instance cubic4027PrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩


private theorem cubic4027UnitData {K : Type*} [Field K] [NumberField K]
    (α : K) (hg : ℚ⟮α⟯ = ⊤) (hr : α ^ 3 + 10 * α + 1 = 0) :
    ∃ a : 𝓞 K, (a : K)=α ∧ Algebra.adjoin ℤ {a}=⊤ ∧ minpoly ℤ a=X^3+10*X+1 ∧
      finrank ℚ K=3 ∧ discr K= -4027 ∧ ∃ b : (𝓞 K)ˣ, b.val=10+a^2 ∧
      ∀ u : (𝓞 K)ˣ, ∃ m : ℤ, u = b ^ m ∨ u = -(b ^ m) := by
  let f : ℤ[X] := X ^ 3 + 10 * X + 1
  have hm : f.Monic := by unfold f; rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  let θ : 𝓞 K := ⟨α, f, hm, by simpa [f, map_ofNat] using hr⟩
  have hi : Irreducible f := by
    apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 17))
    simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 3 + 10 * X + 1 : (ZMod 17)[X]).natDegree = 3 by compute_degree!]; decide
    · intro z; simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
      exact (by decide : ∀ z : ZMod 17, z ^ 3 + 10 * z + 1 ≠ 0) z
  have hmin : minpoly ℤ θ = f := by
    apply map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral]
    apply (minpoly.eq_of_irreducible_of_monic
      (hm.irreducible_iff_irreducible_map_fraction_map.mp hi) _ (hm.map _)).symm
    rw [aeval_map_algebraMap]; change aeval α f = 0; simpa [f, map_ofNat] using hr
  have hK : finrank ℚ K = 3 := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq] at hg
    rw [← hg, show α = (θ : K) from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral, hmin, hm.natDegree_map]
    dsimp [f]; compute_degree!
  have hf : f.discr = -4027 := by
    rw [discr_of_degree_eq_three (by dsimp [f]; compute_degree!)]
    norm_num [f, ← C_ofNat 10, coeff_X_pow, coeff_C_mul, coeff_one, coeff_X]
  have ht := adjoin_eq_top_of_squarefree_discr_minpoly θ hg (by
    rw [hmin, hf, ← Int.squarefree_natAbs]; exact (show Nat.Prime 4027 by norm_num).squarefree)
  have hD : discr K = -4027 := by
    simpa [hmin, ht, hf] using (discr_minpoly_eq_index_sq_mul_discr θ hg).symm
  have hprod : (10 + θ ^ 2) * (-θ) = 1 := by
    apply RingOfIntegers.ext
    change (10 + α ^ 2) * -α = 1; linear_combination -hr
  let b := (IsUnit.of_mul_eq_one (-θ) hprod).unit
  have hb : (b : K) = 10 + α ^ 2 := rfl
  refine ⟨θ,rfl,ht,hmin,hK,hD,b,rfl,?_⟩
  · classical
    have H := InfinitePlace.nrRealPlaces_pos_of_odd_finrank (K := K) (by rw [hK]; decide)
    obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp H
    let σ := InfinitePlace.embedding_of_isReal hw
    have hα : σ α ^ 3 + 10 * σ α + 1 = 0 := by simpa [map_ofNat] using congrArg σ hr
    have hp : 0 < 10 + σ α ^ 2 := by positivity
    have hα' : σ α * (10 + σ α ^ 2) = -1 := by linarith only [hα]
    have hn : σ α < 0 := by by_contra! h; nlinarith [mul_nonneg h hp.le]
    have hl : -1 < σ α := by
      by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (σ α))]
    apply unit_group_of_gap σ b
    · rw [hb, map_add, map_pow, map_ofNat]; linarith [sq_pos_of_ne_zero hn.ne]
    · rw [hb, map_add, map_pow, map_ofNat]
      nlinarith [mul_pos (by linarith : 0 < 1 + σ α) (by linarith : 0 < 1 - σ α)]
    · intro y hy
      have HH := abs_discr_lt_four_mul_unit_cube_add_twentyFour hK (hD ▸ by decide) σ y hy
      rw [hD] at HH; norm_num at HH
      by_contra! h
      have hpow := pow_le_pow_left₀ (zero_lt_one.trans hy).le h 3
      linarith

end NumberField

open Ideal Set
open scoped Pointwise nonZeroDivisors
namespace NumberField
private lemma products {R : Type*} [CommRing R] (a t : R) (n : ℕ) :
    ∀ x ∈ ({ a, t } : Set R) ^ n, ∃ j ≤ n, x = a ^ (n - j) * t ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; rintro x ⟨y, hy, z, hz, rfl⟩
    obtain ⟨j, le, rfl⟩ := ih y hy
    rcases hz with rfl | hz
    · refine ⟨j, by omega, ?_⟩; rw [show n + 1 - j = n - j + 1 by omega, pow_succ]; ring
    · obtain rfl : z = t := hz; exact ⟨j + 1, by omega, by simp [pow_succ, mul_assoc]⟩

private lemma powerIdeal {R : Type*} [CommRing R] (a : R) (h : a ^ 3 + 10 * a + 1 = 0) :
    (Ideal.span {2, 1 + a} : Ideal R) ^ 6 = Ideal.span {1 + 3 * a} := by
  let P : Ideal R := Ideal.span {2, 1 + a}; let t := 1 + a; let w := 1 + 3 * a
  have repr (n : ℕ) : P ^ n = Ideal.span (({ 2, t } : Set R) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ih]; exact Ideal.span_mul_span ..
  let v : Fin 7 → R :=
    ![91 - 3 * a + 9 * a ^ 2, 41 - a + 3 * a ^ 2, 19 + 5 * a + a ^ 2,
      9 + 7 * a + 3 * a ^ 2, 3 - 7 * a + 5 * a ^ 2, -1 - 27 * a - a ^ 2,
      -9 * a - 14 * a ^ 2]
  have div (j : Fin 7) : (2 : R) ^ (6 - j.val) * t ^ j.val = w * v j := by
    fin_cases j <;> dsimp [t, w, v]
    · linear_combination ((-27)) * h
    · linear_combination ((-9)) * h
    · linear_combination ((-3)) * h
    · linear_combination ((-1)) * h
    · linear_combination ((1) + (4) * a ^ 1) * h
    · linear_combination ((3) + (10) * a ^ 1 + (2) * a ^ 2) * h
    · linear_combination ((1) + (5) * a ^ 1 + (6) * a ^ 2 + (1) * a ^ 3) * h
  have mem (j : Fin 7) : (2 : R) ^ (6 - j.val) * t ^ j.val ∈ P ^ 6 := by
    have m :=
      Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (I := P) (show (2 : R) ∈ P from Ideal.subset_span (by simp))
          (6 - j.val))
        (Ideal.pow_mem_pow (I := P) (show t ∈ P from Ideal.subset_span (by simp [t]))
          j.val)
    rwa [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 6)] at m
  apply le_antisymm
  · rw [repr, Ideal.span_le]; intro x hx; obtain ⟨j, hj, rfl⟩ := products 2 t 6 x hx
    exact Ideal.mem_span_singleton.mpr ⟨v ⟨j, by omega⟩, div ⟨j, by omega⟩⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let c : Fin 7 → R := ![-12 * a, 0, -8, 0, 0, 0, 52 + 5 * a ^ 2]
    have good :=
      (P ^ 6).sum_mem (t := Finset.univ)
        (fun (j : Fin 7) _ => (P ^ 6).mul_mem_left (c j) (mem j))
    convert good using 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_two]
    dsimp [t, c]
    linear_combination
      ((77) + (-55) * a ^ 1 + (-107) * a ^ 2 + (-77) * a ^ 3 + (-30) * a ^ 4 +
          (-5) * a ^ 5) *
        h

private lemma dyadicPrime {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (gen : Algebra.adjoin ℤ { a } = ⊤) (minp : minpoly ℤ a = X ^ 3 + 10 * X + 1) :
    let P := Ideal.span ({2, 1 + a} : Set (𝓞 K))
    P.IsPrime ∧ P.absNorm = 2 := by
  intro P
  have hp : ¬2 ∣ RingOfIntegers.exponent a := by
    rw [RingOfIntegers.exponent_eq_one_iff.mpr gen]; decide
  let f : ℤ[X] := X + 1
  have q : f.map (Int.castRingHom (ZMod 2)) = X + 1 := by simp [f]
  have hit : f.map (Int.castRingHom (ZMod 2)) ∈ RingOfIntegers.monicFactorsMod a 2 := by
    rw [RingOfIntegers.mem_monicFactorsMod_iff, q, minp]
    refine ⟨irreducible_of_degree_eq_one (by compute_degree!), by monicity!, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
    refine ⟨X ^ 2 + X + 1, ?_⟩; have h : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    linear_combination (-X ^ 2 + 4 * X) * h
  let Q := (Ideal.primesOverSpanEquivMonicFactorsMod hp).symm ⟨_, hit⟩
  have hQ := Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp hit
  have eq : Q.val = P := by simpa [Q, P, f, add_comm] using hQ
  have deg := Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp hit
  change Q.val.inertiaDeg ℤ = (f.map _).natDegree at deg; rw [q] at deg
  have one : Q.val.inertiaDeg ℤ = 1 := deg.trans (by compute_degree!)
  let := Q.2.1; let := Q.2.2
  let : Infinite (𝓞 K) :=
    Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  have norm := Ideal.natAbs_pow_inertiaDeg (R := 𝓞 K) 2 Q.val
  rw [one, pow_one] at norm
  exact ⟨eq ▸ Q.2.1, eq ▸ norm.symm⟩


open Module
variable {K : Type*} [Field K] [NumberField K]
private abbrev Good (H : Subgroup (ClassGroup (𝓞 K))) (I : Ideal (𝓞 K)) :=
  ∀ hi : I ∈ (Ideal (𝓞 K))⁰, ClassGroup.mk0 ⟨I, hi⟩ ∈ H
private lemma goodPrincipal (H : Subgroup (ClassGroup (𝓞 K))) (z : 𝓞 K) :
    Good H (Ideal.span { z }) := by
  intro h
  rw [(ClassGroup.mk0_eq_one_iff h).mpr ⟨_, rfl⟩]; exact H.one_mem
private lemma goodMul {H : Subgroup (ClassGroup (𝓞 K))} {I J : Ideal (𝓞 K)} (a : Good H I)
    (b : Good H J) : Good H (I * J) := by
  intro hn
  have pair := (mul_mem_nonZeroDivisors (a := I) (b := J)).mp hn
  let i : (Ideal (𝓞 K))⁰ := ⟨I, pair.1⟩
  let j : (Ideal (𝓞 K))⁰ := ⟨J, pair.2⟩
  exact (ClassGroup.mk0.map_mul i j).symm ▸ H.mul_mem (a pair.1) (b pair.2)
private lemma goodFactor {H : Subgroup (ClassGroup (𝓞 K))} {I J : Ideal (𝓞 K)}
    (hj : J ≠ 0) (mul : Good H (I * J)) (b : Good H J) : Good H I := by
  intro hi; let j : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
  have e := mul ((⟨I, hi⟩ : (Ideal (𝓞 K))⁰) * j).prop
  change ClassGroup.mk0 ((⟨I, hi⟩ : (Ideal (𝓞 K))⁰) * j) ∈ H at e; rw [map_mul] at e
  exact (H.mul_mem_cancel_right (b j.prop)).mp e
private lemma fromPrimes (H : Subgroup (ClassGroup (𝓞 K))) (I : Ideal (𝓞 K))
    (h : ∀ J : Ideal (𝓞 K), Prime J → J ∣ I → Good H J) : Good H I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    exact fun e => False.elim (nonZeroDivisors.coe_ne_zero (⟨0, e⟩ : (Ideal (𝓞 K))⁰) rfl)
  | h₂ I hu =>
    obtain rfl : I = ⊤ := by simpa using hu
    simpa using goodPrincipal H 1
  | h₃ I Q _ pq ih =>
    exact
      goodMul (h Q pq (dvd_mul_right ..))
        (ih (fun J pj dj => h J pj (dvd_mul_of_dvd_right dj _)))
private lemma relation {H : Subgroup (ClassGroup (𝓞 K))} {I : Ideal (𝓞 K)} (a : 𝓞 K)
    (h : a ∈ I) (n : ℕ) (hn : 0 < n) (hi : I.absNorm ≠ 0)
    (norm : (Ideal.span { a }).absNorm = I.absNorm * n)
    (good : ∀ J : Ideal (𝓞 K), J.absNorm = n → Good H J) : Good H I := by
  obtain ⟨J, e⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [e, map_mul] at norm
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) norm
  exact
    goodFactor (by intro z; rw [z, map_zero] at eq; omega) (e ▸ goodPrincipal H a)
      (good J eq)
private lemma modMap (I : Ideal (𝓞 K)) (p : ℕ) (hp : p.Prime) (hi : I.absNorm = p) :
    ∃ f : 𝓞 K →+* ZMod p, ∀ x, f x = 0 ↔ x ∈ I := by
  classical
  let inf : Infinite (𝓞 K) :=
    Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  rw [Ideal.absNorm_eq_natCard] at hi
  let fin := Nat.finite_of_card_ne_zero (hi ▸ hp.ne_zero)
  let ft := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let E := (ZMod.ringEquivOfPrime _ hp (Nat.card_eq_fintype_card.symm.trans hi)).symm
  exact
    ⟨E.toRingHom.comp (Ideal.Quotient.mk I), fun x => by
      simp [Ideal.Quotient.eq_zero_iff_mem]⟩
private lemma sameNorm {I J : Ideal (𝓞 K)} (h : I ≤ J) (n : I.absNorm = J.absNorm)
    (nz : I.absNorm ≠ 0) : I = J := by
  have jn : J.absNorm ≠ 0 := n ▸ nz
  obtain ⟨T, e⟩ := Ideal.dvd_iff_le.mpr h; rw [e, map_mul] at n
  have t1 : T.absNorm = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero jn) (by simpa using n)
  rw [Ideal.absNorm_eq_one_iff.mp t1] at e; simpa using e
omit [NumberField K] in
private lemma evalRel {S : Type*} [CommRing S] {a : 𝓞 K} (eq : a ^ 3 + 10 * a + 1 = 0)
    (f : 𝓞 K →+* S) : f a ^ 3 + 10 * f a + 1 = 0 := by
  simpa [map_ofNat] using congrArg f eq
private lemma smallClasses {a : 𝓞 K} (eq : a ^ 3 + 10 * a + 1 = 0)
    (d : finrank ℤ (𝓞 K) = 3)
    (norms :
      (Ideal.span {a - 1}).absNorm = 12 ∧
        (Ideal.span {a + 1}).absNorm = 10 ∧
          (Ideal.span {a + 3}).absNorm = 56 ∧ (Ideal.span {2 * a + 1}).absNorm = 33)
    (P : Ideal (𝓞 K)) (ep : P = Ideal.span {2, 1 + a}) (np : P.absNorm = 2)
    (H : Subgroup (ClassGroup (𝓞 K))) (gp : Good H P) :
    ∀ I : Ideal (𝓞 K), I.absNorm ≤ 17 → Good H I := by
  classical
  have two (I : Ideal (𝓞 K)) (hi : I.absNorm = 2) : Good H I := by
    obtain ⟨f, k⟩ := modMap I 2 (by decide) hi
    have r :=
      (by decide +kernel : ∀ u : ZMod 2, u ^ 3 + 10 * u + 1 = 0 → u = 1) _ (evalRel eq f)
    have le : P ≤ I := by
      rw [ep, Ideal.span_le]; intro x hx; rcases hx with rfl | hx
      · exact (k _).mp (by rw [map_ofNat]; decide)
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact (k _).mp (by rw [map_add, map_one, r]; decide)
    exact sameNorm le (np.trans hi.symm) (np ▸ by decide) ▸ gp
  have charMem (Q : Ideal (𝓞 K)) (pq : Prime Q) (p : ℕ) (pp : p.Prime) (k : ℕ)
    (hk : k ≠ 0) (n : Q.absNorm = p ^ k) : (p : 𝓞 K) ∈ Q := by
    let pr := Ideal.isPrime_of_prime pq
    apply (pr.pow_mem_iff_mem _ (Nat.pos_of_ne_zero hk)).mp
    rw [← Nat.cast_pow, ← n]; exact Q.absNorm_mem
  have g1 (J : Ideal (𝓞 K)) (e : J.absNorm = 1) : Good H J := by
    rw [Ideal.absNorm_eq_one_iff.mp e]; simpa using goodPrincipal H 1
  have normCast (p : ℕ) : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 3 :=
    (Ideal.absNorm_span_natCast p).trans (d ▸ rfl)
  have cn2 : (Ideal.span {(2 : 𝓞 K)}).absNorm = 8 := normCast 2
  have cn3 : (Ideal.span {(3 : 𝓞 K)}).absNorm = 27 := normCast 3
  have dyadic (I : Ideal (𝓞 K)) (hn : I.absNorm ∣ 8) : Good H I := by
    apply fromPrimes; intro Q pq dq
    have dv := (map_dvd Ideal.absNorm dq).trans hn
    have cases : Q.absNorm = 1 ∨ Q.absNorm = 2 ∨ Q.absNorm = 4 ∨ Q.absNorm = 8 := by
      have lo := Nat.le_of_dvd (by decide : 0 < 8) dv
      exact
        (by decide +kernel :
            ∀ x : Fin 9, x.val ∣ 8 → x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 8)
          ⟨_, by omega⟩ dv
    rcases cases with n | n | n | n
    · exact g1 _ n
    · exact two _ n
    · exact
        relation 2 (charMem Q pq 2 (by decide) 2 (by decide) n) 2 (by decide)
          (n ▸ by decide) (by rw [cn2, n]) two
    · exact
        relation 2 (charMem Q pq 2 (by decide) 3 (by decide) n) 1 (by decide)
          (n ▸ by decide) (by rw [cn2, n]) g1
  have three (I : Ideal (𝓞 K)) (n : I.absNorm = 3) : Good H I := by
    obtain ⟨f, k⟩ := modMap I 3 (by decide) n
    have r :=
      (by decide +kernel : ∀ u : ZMod 3, u ^ 3 + 10 * u + 1 = 0 → u = 1) _ (evalRel eq f)
    apply
      relation (a - 1) ((k _).mp (by simp [r])) 4 (by decide) (n ▸ by decide)
        (by rw [norms.1, n])
    exact fun J j => dyadic J (j ▸ by decide)
  intro I hI; by_cases iz : I = 0
  · subst I
    exact fun h => False.elim (nonZeroDivisors.coe_ne_zero (⟨0, h⟩ : (Ideal (𝓞 K))⁰) rfl)
  apply fromPrimes; intro Q pq dq
  have qi := pq.ne_zero
  have qn :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors
      (⟨Q, mem_nonZeroDivisors_of_ne_zero qi⟩ : (Ideal (𝓞 K))⁰)
  have inorm :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors
      (⟨I, mem_nonZeroDivisors_of_ne_zero iz⟩ : (Ideal (𝓞 K))⁰)
  have le : Q.absNorm ≤ 17 :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero inorm) (map_dvd Ideal.absNorm dq)).trans hI
  let pr := Ideal.isPrime_of_prime pq; let mx := pr.isMaximal qi
  obtain ⟨p, k, hk, mem, prime, n⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
  have ple : p ≤ 17 := (Nat.le_pow hk).trans (n ▸ le)
  have kl : k ≤ 4 := by
    by_contra! g
    have :=
      (Nat.pow_le_pow_left prime.two_le 5).trans
        (Nat.pow_le_pow_right prime.pos (by omega : 5 ≤ k))
    omega
  have vals :
    (Q.absNorm ∣ 8) ∨
      Q.absNorm = 3 ∨
        Q.absNorm = 5 ∨
          Q.absNorm = 7 ∨
            Q.absNorm = 9 ∨
              Q.absNorm = 11 ∨ Q.absNorm = 13 ∨ Q.absNorm = 16 ∨ Q.absNorm = 17 := by
    rw [n]
    exact
      (by decide +kernel :
          ∀ p : Fin 18,
            ∀ k : Fin 5,
              p.val.Prime →
                0 < k.val →
                  p.val ^ k.val ≤ 17 →
                    (p.val ^ k.val ∣ 8) ∨
                      p.val ^ k.val = 3 ∨
                        p.val ^ k.val = 5 ∨
                          p.val ^ k.val = 7 ∨
                            p.val ^ k.val = 9 ∨
                              p.val ^ k.val = 11 ∨
                                p.val ^ k.val = 13 ∨
                                  p.val ^ k.val = 16 ∨ p.val ^ k.val = 17)
        ⟨p, by omega⟩ ⟨k, by omega⟩ prime hk (n ▸ le)
  rcases vals with v | v | v | v | v | v | v | v | v
  · exact dyadic Q v
  · exact three Q v
  · obtain ⟨f, z⟩ := modMap Q 5 (by decide) v
    have r :=
      (by decide +kernel : ∀ u : ZMod 5, u ^ 3 + 10 * u + 1 = 0 → u + 1 = 0) _
        (evalRel eq f)
    exact
      relation (a + 1) ((z _).mp (by simpa using r)) 2 (by decide) qn
        (by rw [norms.2.1, v]) two
  · obtain ⟨f, z⟩ := modMap Q 7 (by decide) v
    have r :=
      (by decide +kernel : ∀ u : ZMod 7, u ^ 3 + 10 * u + 1 = 0 → u + 3 = 0) _
        (evalRel eq f)
    exact
      relation (a + 3) ((z _).mp (by simpa [map_ofNat] using r)) 8 (by decide) qn
        (by rw [norms.2.2.1, v]) (fun J j => dyadic J (by rw [j]))
  · exact
      relation 3 (charMem Q pq 3 (by decide) 2 (by decide) v) 3 (by decide) qn
        (by rw [cn3, v]) three
  · obtain ⟨f, z⟩ := modMap Q 11 (by decide) v
    have r :=
      (by decide +kernel : ∀ u : ZMod 11, u ^ 3 + 10 * u + 1 = 0 → 2 * u + 1 = 0) _
        (evalRel eq f)
    exact
      relation (2 * a + 1) ((z _).mp (by simpa [map_ofNat] using r)) 3 (by decide) qn
        (by rw [norms.2.2.2, v]) three
  · obtain ⟨f, _⟩ := modMap Q 13 (by decide) v
    exact
      False.elim
        ((by decide +kernel : ∀ u : ZMod 13, u ^ 3 + 10 * u + 1 ≠ 0) _ (evalRel eq f))
  · have dv :=
      Ideal.absNorm_dvd_absNorm_of_le
        ((Ideal.span_singleton_le_iff_mem Q).mpr
          (charMem Q pq 2 (by decide) 4 (by decide) v))
    rw [v, normCast 2] at dv; contradiction
  · obtain ⟨f, _⟩ := modMap Q 17 (by decide) v
    exact
      False.elim
        ((by decide +kernel : ∀ u : ZMod 17, u ^ 3 + 10 * u + 1 ≠ 0) _ (evalRel eq f))

open Polynomial Module
variable {K : Type*} [Field K] [NumberField K]
private lemma residueTest (a : 𝓞 K) (gen : Algebra.adjoin ℤ { a } = ⊤)
    (mp : minpoly ℤ a = X ^ 3 + 10 * X + 1) (p : ℕ) (r : ZMod p)
    (hr : r ^ 3 + 10 * r + 1 = 0) : ∃ f : 𝓞 K →+* ZMod p, f a = r := by
  let b := PowerBasis.ofAdjoinEqTop' a.isIntegral gen
  have bg : b.gen = a := by simp [b]
  have rt : aeval r (minpoly ℤ b.gen) = 0 := by rw [bg, mp]; simpa [map_ofNat] using hr
  exact ⟨(b.lift r rt).toRingHom, bg ▸ b.lift_gen r rt⟩
private lemma stripPower {R : Type*} [CommRing R] (b : Rˣ) (m : ℤ) {k : ℕ} (hk : 0 < k)
    (a z : R) (eq : a * (b ^ m).val = z ^ k) :
    ∃ j : Fin k, ∃ v : R, a * b.val ^ j.val = v ^ k := by
  let j : Fin k :=
    ⟨(m % k).toNat, by
      have := Int.emod_lt_of_pos m (show 0 < (k : ℤ) by exact_mod_cast hk); omega⟩
  have e : m = (j.val : ℤ) + (m / k) * (k : ℤ) := by
    have := Int.emod_add_mul_ediv m k
    dsimp [j]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hk.ne'))]
    linarith [mul_comm (k : ℤ) (m / k)]
  let u := b ^ (m / k)
  have em : b ^ m = b ^ j.val * u ^ k := by
    rw [show b ^ m = b ^ ((j.val : ℤ) + (m / k) * (k : ℤ)) from congrArg (b ^ ·) e,
      zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
  rw [em, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at eq
  refine ⟨j, z * ↑(u⁻¹), ?_⟩; rw [mul_pow, ← eq]
  calc
    a * ↑b ^ j.val = a * (↑b ^ j.val * (↑u * ↑(u⁻¹)) ^ k) := by simp
    _ = _ := by rw [mul_pow]; ring
private lemma obstruction (a : 𝓞 K) (gen : Algebra.adjoin ℤ { a } = ⊤)
    (mp : minpoly ℤ a = X ^ 3 + 10 * X + 1) (b : (𝓞 K)ˣ) (hb : b.val = 10 + a ^ 2)
    (all : ∀ u : (𝓞 K)ˣ, ∃ m : ℤ, u = b ^ m ∨ u = -(b ^ m)) {P : Ideal (𝓞 K)}
    (pow6 : P ^ 6 = Ideal.span {1 + 3 * a}) (n k : ℕ)
    (cases : (n = 2 ∧ k = 3) ∨ (n = 3 ∧ k = 2)) : ¬(P ^ n).IsPrincipal := by
  intro pri; obtain ⟨z, ez⟩ := pri.principal
  have nk : n * k = 6 := by rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have pos : 0 < k := by rcases cases with h | h <;> omega
  have asso : Associated (1 + 3 * a) (z ^ k) :=
    Ideal.span_singleton_eq_span_singleton.mp
      (by rw [← pow6, ← nk, pow_mul, ez, Ideal.span_singleton_pow])
  obtain ⟨u, eu⟩ := asso; obtain ⟨m, hm⟩ := all u
  obtain ⟨s, j, v, e⟩ :
    ∃ (s : Bool) (j : Fin k) (v : 𝓞 K),
      (if s then (1 : 𝓞 K) else -1) * (1 + 3 * a) * (10 + a ^ 2) ^ j.val = v ^ k := by
    rcases hm with h | h
    · obtain ⟨j, v, e⟩ := stripPower b m pos (1 + 3 * a) z (h ▸ eu)
      exact ⟨true, j, v, by simpa [hb] using e⟩
    · rw [h] at eu
      obtain ⟨j, v, e⟩ :=
        stripPower b m pos (-(1 + 3 * a)) z
          (by simpa only [Units.val_neg, mul_neg, neg_mul] using eu)
      exact
        ⟨false, j, v, by
          simpa only [Bool.false_eq_true, ite_false, neg_one_mul, hb] using e⟩
  have test (p : ℕ) (r : ZMod p) (rt : r ^ 3 + 10 * r + 1 = 0)
    (no :
      ∀ t : ZMod p,
        (if s then (1 : ZMod p) else -1) * (1 + 3 * r) * (10 + r ^ 2) ^ j.val ≠ t ^ k) :
    False := by
    obtain ⟨f, h⟩ := residueTest a gen mp p r rt; apply no (f v)
    simpa [apply_ite f, map_ofNat, h] using congrArg f e
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases s <;> fin_cases j <;>
      first
      | exact test 31 17 (by decide +kernel) (by decide +kernel)
      | exact test 7 4 (by decide +kernel) (by decide +kernel)
  · cases s <;> fin_cases j <;> exact test 5 4 (by decide +kernel) (by decide +kernel)
private def companionCell (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val < n - 1 then (if i.val = j.val + 1 then 1 else 0)
    else (if i.val = 0 then -1 else if i.val = 1 then -10 else 0)
private lemma normRelations (a : 𝓞 K) (gen : Algebra.adjoin ℤ { a } = ⊤)
    (mp : minpoly ℤ a = X ^ 3 + 10 * X + 1) :
    (Ideal.span {a - 1}).absNorm = 12 ∧
      (Ideal.span {a + 1}).absNorm = 10 ∧
        (Ideal.span {a + 3}).absNorm = 56 ∧ (Ideal.span {2 * a + 1}).absNorm = 33 := by
  let b := PowerBasis.ofAdjoinEqTop' a.isIntegral gen
  have bg : b.gen = a := by simp [b]
  have dim : b.dim = 3 := by rw [← b.natDegree_minpoly, bg, mp]; compute_degree!
  have mat : Algebra.leftMulMatrix b.basis a = companionCell b.dim := by
    rw [← bg, b.leftMulMatrix, b.minpolyGen_eq, bg, mp]; ext i j
    simp only [companionCell, Matrix.of_apply, coeff_add, coeff_X_pow, coeff_ofNat_mul,
      coeff_X, coeff_one]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> norm_num <;> omega
  have comp (n : ℕ) (h : n = 3) :
    ((companionCell n - 1).det).natAbs = 12 ∧
      ((companionCell n + 1).det).natAbs = 10 ∧
        ((companionCell n + 3).det).natAbs = 56 ∧
          (((2 : Matrix (Fin n) (Fin n) ℤ) * companionCell n + 1).det).natAbs = 33 :=
    by subst n; decide +kernel
  simp only [Ideal.absNorm_span_singleton, Algebra.norm_eq_matrix_det b.basis, map_sub,
    map_add, map_mul, map_one, map_ofNat, mat]
  exact comp b.dim dim

private lemma boundedRep (c : ClassGroup (𝓞 K)) (dim : finrank ℚ K = 3)
    (D : discr K = -4027) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ I.val.absNorm ≤ 17 := by
  have places : InfinitePlace.nrComplexPlaces K = 1 := by
    have e := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [dim] at e; by_contra ne; have z : InfinitePlace.nrComplexPlaces K = 0 := by omega
    have sign := sign_discr K; rw [D, z] at sign; contradiction
  obtain ⟨I, rep, le⟩ := exists_ideal_in_class_of_norm_le c
  refine ⟨I, rep, ?_⟩; rw [dim, places, D] at le
  have sqrt : Real.sqrt 4027 < 63.5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4027)]
  norm_num [Nat.factorial] at le
  by_contra! high
  have big : (18 : ℝ) ≤ I.val.absNorm := by exact_mod_cast (by omega : 18 ≤ I.val.absNorm)
  have e := big.trans le; field_simp [Real.pi_ne_zero] at e
  nlinarith [Real.pi_gt_d2]

/-- **The class of the prime (2, 1 + α) generates the cubic class group of order six.**
Let $\alpha$ be a root of $X^3+10X+1$. The square and cube of $(2,1+\alpha)$ are nonprincipal.
A power of this prime is principal exactly when its exponent is a multiple of six.
The fundamental unit and the principality of the sixth power are taken as known.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Examples 3.48, 4.7 and 5.14, pp. 64–65, 71 and 93. The small-norm relations and the joint square and cube residue certificates are derived here. -/
public theorem minus_4027_cubic_dyadic_class_generates_c6 (α : K) (gen : ℚ⟮α⟯ = ⊤)
    (eq : α ^ 3 + 10 * α + 1 = 0) :
    ∃ a : 𝓞 K,
      (a : K) = α ∧
        let P := Ideal.span {2, 1 + a}
        ∃ hP : P ∈ (Ideal (𝓞 K))⁰,
          P.IsPrime ∧
            P.absNorm = 2 ∧
              (∃ E : Multiplicative (ZMod 6) ≃* ClassGroup (𝓞 K),
                  E (Multiplicative.ofAdd 1) = ClassGroup.mk0 ⟨P, hP⟩) ∧
                orderOf (ClassGroup.mk0 ⟨P, hP⟩) = 6 ∧
                  ¬(P ^ 2).IsPrincipal ∧
                    ¬(P ^ 3).IsPrincipal ∧ ∀ k : ℕ, (P ^ k).IsPrincipal ↔ 6 ∣ k := by
  obtain ⟨a, ha, top, mp, dim, D, b, hb, units⟩ :=
    cubic4027UnitData α gen eq
  have ar : a ^ 3 + 10 * a + 1 = 0 := by
    have e := minpoly.aeval ℤ a; rw [mp] at e
    simpa [map_ofNat] using e
  let P := Ideal.span ({2, 1 + a} : Set (𝓞 K))
  obtain ⟨pr, norm⟩ := dyadicPrime a top mp
  have nz : P ≠ 0 := by
    intro h; change P.absNorm = 2 at norm; rw [h, map_zero] at norm
    contradiction
  let p : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero nz⟩
  let g := ClassGroup.mk0 p
  have six := powerIdeal a ar
  have e2 := obstruction a top mp b hb units six 2 3 (Or.inl ⟨rfl, rfl⟩)
  have e3 := obstruction a top mp b hb units six 3 2 (Or.inr ⟨rfl, rfl⟩)
  have principal (k : ℕ) : (P ^ k).IsPrincipal ↔ g ^ k = 1 := by
    rw [show g ^ k = ClassGroup.mk0 (p ^ k) from (map_pow ..).symm]
    exact (ClassGroup.mk0_eq_one_iff (p ^ k).prop).symm
  have ord : orderOf g = 6 := by
    have dv := orderOf_dvd_iff_pow_eq_one.mpr ((principal 6).mp ⟨_, six⟩)
    have h2 := (principal 2).not.mp e2; have h3 := (principal 3).not.mp e3
    rw [← orderOf_dvd_iff_pow_eq_one] at h2 h3
    exact
      (by decide +kernel : ∀ x : Fin 7, x.val ∣ 6 → ¬x.val ∣ 2 → ¬x.val ∣ 3 → x.val = 6)
        ⟨orderOf g, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 6) dv)⟩ dv h2 h3
  have all (c : ClassGroup (𝓞 K)) : c ∈ Subgroup.zpowers g := by
    obtain ⟨I, rfl, le⟩ := boundedRep c dim D
    have res :=
      smallClasses ar ((RingOfIntegers.rank K).trans dim) (normRelations a top mp) P rfl
        norm (Subgroup.zpowers g) (fun _ => Subgroup.mem_zpowers g) I.val le
    exact res I.prop
  let E :=
    zmodMulEquivOfGenerator all
      ((orderOf_eq_card_of_forall_mem_zpowers all).symm.trans ord)
  exact
    ⟨a, ha, p.prop, pr, norm, ⟨E, zmodMulEquivOfGenerator_apply_ofAdd_one ..⟩, ord, e2,
      e3, fun k => (principal k).trans (ord ▸ orderOf_dvd_iff_pow_eq_one.symm)⟩
end NumberField
