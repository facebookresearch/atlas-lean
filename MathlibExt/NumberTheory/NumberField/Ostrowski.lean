/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Place
public import Mathlib.Analysis.AbsoluteValue.Equivalence
import MathlibExt.Analysis.AbsoluteValue.Nonarchimedean
import Mathlib.NumberTheory.Ostrowski
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Trace.Basic

/-!
# Ostrowski's theorem for number fields

## References

* Keith Conrad, *Ostrowski for number fields* (PDF dated February 9, 2026), §2, pp. 1–3,
  and Theorem 3.2, pp. 3–5.
  https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf
-/

public section

namespace NumberField

open IsDedekindDomain Module
open scoped NNReal

variable {K : Type*} [Field K] [NumberField K]

private theorem exists_finite_of_bounded (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial)
    (h : ∀ n : ℕ, v n ≤ 1) : ∃ P : HeightOneSpectrum (𝓞 K),
      v.IsEquiv (HeightOneSpectrum.adicAbv K P) := by
  have hna := v.isNonarchimedean_of_natCast_le_one h
  let w : Valuation K ℝ≥0 := {
    toFun := fun x ↦ ⟨v x, v.nonneg _⟩
    map_zero' := NNReal.eq (map_zero v)
    map_one' := NNReal.eq (map_one v)
    map_mul' := fun x y ↦ NNReal.eq (map_mul v x y)
    map_add_le_max' := hna }
  have hO (x : 𝓞 K) : v (x : K) ≤ 1 :=
    (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp x.isIntegral_coe.tower_top
  let I : Ideal (𝓞 K) := {
    carrier := {x | v (x : K) < 1}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy ↦ (hna (x : K) y).trans_lt (max_lt hx hy)
    smul_mem' := fun r x hx ↦ by
      change v ((r : K) * x) < 1
      rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (hO r)).trans_lt hx }
  have hI (x : 𝓞 K) : x ∈ I ↔ v (x : K) < 1 := Iff.rfl
  have hprime : I.IsPrime := by
    apply Ideal.isPrime_iff.mpr
    refine ⟨(Ideal.ne_top_iff_one I).mpr (by simp [hI]), fun {x y} hxy ↦ ?_⟩
    contrapose! hxy
    simp only [hI, not_lt] at hxy ⊢
    change 1 ≤ v ((x : K) * y)
    rw [map_mul]; exact one_le_mul_of_one_le_of_one_le hxy.1 hxy.2
  have hbot : I ≠ ⊥ := by
    obtain ⟨x, hx, hsmall⟩ := hv.exists_abv_lt_one
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    have hb0 : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hb)
    rw [map_div₀, div_lt_one (v.pos hb0)] at hsmall
    have ha : a ∈ I := (hI _).mpr (hsmall.trans_le (hO b))
    intro h0
    rw [h0, Ideal.mem_bot] at ha
    simp [ha] at hx
  let P : HeightOneSpectrum (𝓞 K) := ⟨I, hprime, hbot⟩
  refine ⟨P, AbsoluteValue.IsEquiv.symm (AbsoluteValue.isEquiv_of_lt_one_imp ?_ ?_)⟩
  · obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hbot
    exact ⟨(a : K), RingOfIntegers.coe_ne_zero_iff.mpr ha0,
      ((P.adicAbv_coe_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P) a).mpr ha).ne⟩
  · intro x hx
    have hval : P.valuation K x < 1 :=
      (WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P)).mp hx
    obtain ⟨a, d, he⟩ := P.exists_primeCompl_mul_eq_of_integer x hval.le
    have hd0 : P.valuation K (d : 𝓞 K) = 1 :=
      P.valuation_eq_one_iff_notMem.mpr (Ideal.mem_primeCompl_iff.mp d.2)
    change x * ((d : 𝓞 K) : K) = (a : K) at he
    have ham : a ∈ I := (P.valuation_lt_one_iff_mem (K := K) a).mp (by
      change P.valuation K (a : K) < 1
      rw [← he, map_mul, hd0, mul_one]; exact hval)
    have hdv : v ((d : 𝓞 K) : K) = 1 := le_antisymm (hO _) (not_lt.mp d.2)
    have hprod := congrArg v he
    rw [map_mul, hdv, mul_one] at hprod
    exact hprod ▸ (hI _).mp ham

-- If all conjugates of x are bounded by one, so are those of every x^n. A trace-dual basis
-- bounds the rational coordinates of those powers uniformly in the usual absolute value.
private theorem le_one_of_conjugates (v : AbsoluteValue K ℝ)
    (hq : (v.comp (algebraMap ℚ K).injective).IsEquiv Rat.AbsoluteValue.real) (x : K)
    (hx : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 1) : v x ≤ 1 := by
  classical
  let b := Module.finBasis ℚ K
  let N (i : Fin (finrank ℚ K)) := ⌈∑ σ : K →ₐ[ℚ] ℂ, ‖σ (b i)‖⌉₊
  have hcoord (n : ℕ) (i : Fin (finrank ℚ K)) :
      v (algebraMap ℚ K (b.traceDual.repr (x ^ n) i)) ≤ v (N i : K) := by
    have hh := Algebra.traceForm_apply ℚ (x ^ n) (b i)
    rw [Basis.traceDual_repr_apply, hh]
    let q := Algebra.trace ℚ K (x ^ n * b i)
    change (v.comp (algebraMap ℚ K).injective) q ≤ v (N i : K)
    rw [← map_natCast (algebraMap ℚ K) (N i)]
    apply (hq q (N i)).mpr
    change |(q : ℝ)| ≤ |((N i : ℚ) : ℝ)|
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (N i) : (0 : ℝ) ≤ N i),
      ← Complex.norm_ratCast]
    change ‖algebraMap ℚ ℂ q‖ ≤ _
    rw [show algebraMap ℚ ℂ q = _ from trace_eq_sum_embeddings ℂ (x := x ^ n * b i)]
    refine (norm_sum_le _ _).trans <| le_trans (Finset.sum_le_sum fun σ _ ↦ ?_) (Nat.le_ceil _)
    rw [map_mul, map_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx _))
  by_contra! hbad
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ i, v (N i : K) * v (b.traceDual i)) hbad
  apply hn.not_ge
  calc v x ^ n = v (∑ i, b.traceDual.repr (x ^ n) i • b.traceDual i) := by
         rw [Basis.sum_repr, map_pow]
    _ ≤ _ := v.sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
      rw [Rat.smul_def, map_mul]
      exact mul_le_mul_of_nonneg_right (hcoord n i) (v.nonneg _)

private theorem exists_infinite_of_unbounded (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial)
    (h : ¬∀ n : ℕ, v n ≤ 1) : ∃ w : InfinitePlace K, v.IsEquiv w.1 := by
  classical
  by_contra! hn
  let f : Option (InfinitePlace K) → AbsoluteValue K ℝ := Option.elim' v Subtype.val
  have hp : Pairwise fun i j ↦ ¬(f i).IsEquiv (f j) := by
    intro i j hij
    cases i with
    | none => cases j with
              | none => exact (hij rfl).elim
              | some w => exact hn w
    | some w => cases j with
                | none => exact fun he ↦ hn w he.symm
                | some z => exact fun he ↦ hij (congrArg some (InfinitePlace.eq_iff_isEquiv.mpr he))
  have hnt : ∀ i, (f i).IsNontrivial := fun i ↦ by cases i with
    | none => exact hv
    | some w => exact w.isNontrivial
  obtain ⟨x, hx, hs⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv hnt hp none
  have hq : (v.comp (algebraMap ℚ K).injective).IsEquiv Rat.AbsoluteValue.real :=
    Rat.AbsoluteValue.equiv_real_of_unbounded fun hb ↦ h fun n ↦ by simpa using hb n
  exact hx.not_ge (le_one_of_conjugates v hq x fun σ ↦
    (hs (some (InfinitePlace.mk σ.toRingHom)) (by simp)).le)

/-- **Absolute value of a place.** For a place of a number field $K$, its absolute value is
$x\mapsto|\sigma(x)|$ at the infinite place of an embedding $\sigma:K\hookrightarrow\mathbb C$,
and $x\mapsto N(\mathfrak p)^{-\operatorname{ord}_{\mathfrak p}(x)}$ for $x\ne0$, with value
zero at zero, at the finite place of a prime $\mathfrak p$. The finite normalization here uses
the reciprocal of the residue-field size.

Source: Keith Conrad, *Ostrowski for number fields*, §2, pp. 1–3
([PDF](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf)). -/
@[expose] def Place.absoluteValue (w : Place K) : AbsoluteValue K ℝ :=
  Sum.elim Subtype.val Subtype.val w

private theorem finitePlace_eq_adicAbv (w : FinitePlace K) :
    w.val = HeightOneSpectrum.adicAbv K w.maximalIdeal := by
  ext x
  change w x = _
  rw [← w.norm_embedding_eq x, FinitePlace.norm_embedding]

private theorem infinite_not_equiv_finite (v : InfinitePlace K) (w : FinitePlace K) :
    ¬v.val.IsEquiv w.val := by
  intro he
  have hv : v.val (2 : K) = 2 := by
    change v 2 = _
    rw [← v.norm_embedding_eq, map_ofNat, Complex.norm_ofNat]
  have hw := HeightOneSpectrum.adicAbv_natCast_le_one K w.maximalIdeal 2
  rw [← finitePlace_eq_adicAbv] at hw
  have := he.le_one_iff.mpr hw
  norm_num [hv] at this

private theorem place_eq_of_isEquiv (v w : Place K) (h : v.absoluteValue.IsEquiv w.absoluteValue) :
    v = w := by
  cases v with
  | inl v =>
    cases w with
    | inl w => exact congrArg Sum.inl (InfinitePlace.eq_iff_isEquiv.mpr h)
    | inr w => exact (infinite_not_equiv_finite v w h).elim
  | inr v =>
    cases w with
    | inl w => exact (infinite_not_equiv_finite w v h.symm).elim
    | inr w =>
      apply congrArg Sum.inr <| FinitePlace.maximalIdeal_injective ?_
      apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
      ext x
      change v.val.IsEquiv w.val at h
      rw [finitePlace_eq_adicAbv v, finitePlace_eq_adicAbv w] at h
      exact (v.maximalIdeal.adicAbv_coe_lt_one_iff _ x).symm.trans
        (h.lt_one_iff.trans (w.maximalIdeal.adicAbv_coe_lt_one_iff _ x))

/-- **Ostrowski's theorem for number fields.** Every nontrivial real-valued absolute value on
a number field $K$ is equivalent to that of exactly one place: either a nonzero prime ideal of
$\mathcal O_K$ or an embedding $K\hookrightarrow\mathbb C$ taken up to complex conjugation.
Equivalence means that the two absolute values induce the same comparisons of sizes.

Source: Keith Conrad, *Ostrowski for number fields*, §2 and Theorem 3.2, pp. 1–5
([PDF](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf)). -/
theorem existsUnique_place_isEquiv (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    ∃! w : Place K, v.IsEquiv w.absoluteValue := by
  suffices ∃ w : Place K, v.IsEquiv w.absoluteValue by
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw, fun w' hw' ↦ place_eq_of_isEquiv _ _ (hw'.symm.trans hw)⟩
  by_cases hb : ∀ n : ℕ, v n ≤ 1
  · obtain ⟨P, hP⟩ := exists_finite_of_bounded v hv hb
    refine ⟨Place.finitePlace (FinitePlace.mk P), ?_⟩
    change v.IsEquiv (FinitePlace.mk P).val
    rwa [finitePlace_eq_adicAbv, FinitePlace.maximalIdeal_mk]
  · obtain ⟨w, hw⟩ := exists_infinite_of_unbounded v hv hb
    exact ⟨Place.infinitePlace w, hw⟩

end NumberField
