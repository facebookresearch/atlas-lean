/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineEhrhart
public import MathlibExt.Combinatorics.CanonicalLineInterlacing
public import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
public import MathlibExt.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties
import MathlibExt.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero
import MathlibExt.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn
import Mathlib

/-!
# The set of attainable canonical-line roots is connected

For `d ≥ 1`, the set `Ω_d` of canonical-line roots of degree-`d` CL-polynomials with
nonnegative, palindromic h-star coefficients is the segment of the canonical line between the
lowest and the highest root of the symmetric basis polynomial `p^d_0`, and hence connected.

## Proof

The roots of an SNN CL-polynomial of degree `d` lie in the CL-span of `p^d_0` (Theorem 4 of the
source). Conversely, every point of that segment is a root of such a polynomial, by induction on
`d`: multiplying by `2X + 1` keeps the property (Lemma 6), so `Ω_d ⊆ Ω_{d+1}`, and a point above
the highest root of `p^d_0` and at most the highest root of `p^{d+1}_0` is a root of
`p^{d+1}_0 + w (2X + 1) p^d_0` for some `w ≥ 0`, which is SNN and, being CL-interlaced by `p^d_0`
(Lemmas 4 and 5), a CL-polynomial. Writing a polynomial whose roots lie on the canonical line as a
product over its roots makes the choice of `w` explicit.

## References

* Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
  INTEGERS 25 (2025), Article A68, Theorem 6 and its proof.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public noncomputable section

/-- **Property (♢).** For a complex polynomial $f$ of degree $d$ and a natural number $i$, let
$h^*_i(f)$ be the coefficient of $t^i$ in $(1 - t)^{d+1} \sum_{k \ge 0} f(k)\, t^k$. Then $f$ has
property (♢) when $f \ne 0$ and its $h^*$-coefficients $h^*_0(f), \dots, h^*_d(f)$ are real,
nonnegative and palindromic, that is, $h^*_i(f) = h^*_{d-i}(f)$ for $0 \le i \le d$.

For CL-polynomials the paper notes that palindromicity is automatic; it is kept here as part of
the property.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of `(♢)`.
-/
public def HasDiamond (f : Polynomial ℂ) : Prop :=
  f ≠ 0 ∧
    (∀ i ≤ f.natDegree, hStarCoeff f i = hStarCoeff f (f.natDegree - i)) ∧
    ∀ i ≤ f.natDegree, 0 ≤ (hStarCoeff f i).re ∧ (hStarCoeff f i).im = 0

/-- **The set $\Omega_d$ of attainable canonical-line roots.** For a natural number $d$,
$\Omega_d$ is the set of complex numbers $z$ on the canonical line such that $z$ is a root of
some CL-polynomial of degree $d$ satisfying $(\diamondsuit)$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of `Ω_d`.
-/
public def canonicalLineRootSet (d : ℕ) : Set ℂ :=
  {z | z ∈ canonicalLine ∧
    ∃ f : Polynomial ℂ, f.natDegree = d ∧ IsCL f ∧ HasDiamond f ∧ f.IsRoot z}

namespace CanonicalLineRootSet

/-! ### CL-polynomials -/

private theorem clQuadraticProduct_cons (c : ℝ) (cs : List ℝ) :
    clQuadraticProduct (c :: cs) = (X ^ 2 + X + C (c : ℂ)) * clQuadraticProduct cs := by
  simp [clQuadraticProduct]

private theorem clQuadraticProduct_monic (cs : List ℝ) : (clQuadraticProduct cs).Monic := by
  induction cs with
  | nil => simp [clQuadraticProduct]
  | cons c cs ih =>
    rw [clQuadraticProduct_cons]
    refine Monic.mul ?_ ih
    have h : (X ^ 2 + X + C (c : ℂ) : ℂ[X]) = X ^ 2 + (X + C (c : ℂ)) := by ring
    rw [h]
    exact (monic_X_pow 2).add_of_left (by
      rw [degree_X_pow]
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (by rw [degree_X]; norm_num)
        (lt_of_le_of_lt degree_C_le (by norm_num))))

private theorem natDegree_two_mul_X_add_one : (2 * X + 1 : ℂ[X]).natDegree = 1 := by
  rw [show (2 : ℂ[X]) = C (2 : ℂ) from (map_ofNat C 2).symm, ← C_1, natDegree_add_C,
    natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0), natDegree_X]

private theorem two_mul_X_add_one_ne_zero : (2 * X + 1 : ℂ[X]) ≠ 0 := by
  intro h
  have := natDegree_two_mul_X_add_one
  rw [h, natDegree_zero] at this
  exact zero_ne_one this

private theorem natDegree_two_mul_X_add_one_mul {f : ℂ[X]} (hf : f ≠ 0) :
    ((2 * X + 1) * f).natDegree = f.natDegree + 1 := by
  rw [natDegree_mul two_mul_X_add_one_ne_zero hf, natDegree_two_mul_X_add_one, add_comm]

private theorem isCL_ne_zero {f : ℂ[X]} (hf : IsCL f) : f ≠ 0 := by
  obtain ⟨a, cs, ha, -, hfac⟩ := hf
  have hC : C (a : ℂ) ≠ 0 := by simpa using ha
  have hQ := (clQuadraticProduct_monic cs).ne_zero
  split at hfac
  · rw [hfac.1]
    exact mul_ne_zero hC hQ
  · rw [hfac.1]
    exact mul_ne_zero (mul_ne_zero hC two_mul_X_add_one_ne_zero) hQ

private theorem eval_clQuadraticProduct_sub_one (cs : List ℝ) (x : ℂ) :
    (clQuadraticProduct cs).eval (x - 1) = (clQuadraticProduct cs).eval (-x) := by
  induction cs with
  | nil => simp [clQuadraticProduct]
  | cons c cs ih =>
    rw [clQuadraticProduct_cons, eval_mul, eval_mul, ih]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    ring

/-- A CL-polynomial satisfies the reflection equation `f(X - 1) = (-1)^d f(-X)`. -/
private theorem isCL_functionalEquation {f : ℂ[X]} (hf : IsCL f) :
    f.comp (X - 1) = C ((-1 : ℂ) ^ f.natDegree) * f.comp (-X) := by
  obtain ⟨a, cs, -, -, hfac⟩ := hf
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_neg, eval_X, eval_one]
  split at hfac
  · rename_i heven
    obtain ⟨hfe, -⟩ := hfac
    rw [heven.neg_one_pow, one_mul, hfe]
    simp only [eval_mul, eval_C, eval_clQuadraticProduct_sub_one]
  · rename_i hodd
    obtain ⟨hfe, -⟩ := hfac
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow, hfe]
    simp only [eval_mul, eval_C, eval_add, eval_ofNat, eval_X, eval_one,
      eval_clQuadraticProduct_sub_one]
    ring

/-- For a CL-polynomial, property (♢) is the SNN property. -/
private theorem hasDiamond_of_isCL_of_isSNN {f : ℂ[X]} (hcl : IsCL f) (hsnn : IsSNN f) :
    HasDiamond f :=
  ⟨hsnn.1, (functionalEquation_iff_hStar_palindromic f hsnn.1).1 (isCL_functionalEquation hcl),
    hsnn.2⟩

private theorem isSNN_of_hasDiamond {f : ℂ[X]} (h : HasDiamond f) : IsSNN f := ⟨h.1, h.2.2⟩

/-- Multiplying a CL-polynomial by `2X + 1` gives a CL-polynomial. -/
private theorem isCL_two_mul_X_add_one_mul {f : ℂ[X]} (hf : IsCL f) :
    IsCL ((2 * X + 1) * f) := by
  have hf0 := isCL_ne_zero hf
  have hdeg := natDegree_two_mul_X_add_one_mul hf0
  obtain ⟨a, cs, ha, hcs, hfac⟩ := hf
  split at hfac
  · rename_i heven
    obtain ⟨hfe, hlen⟩ := hfac
    have hodd : ¬ Even ((2 * X + 1) * f).natDegree := by
      rw [hdeg, Nat.even_add_one]
      exact not_not.mpr heven
    refine ⟨a, cs, ha, hcs, ?_⟩
    simp only [hodd, ↓reduceIte]
    rw [hdeg]
    refine ⟨by rw [hfe]; ring, ?_⟩
    obtain ⟨k, hk⟩ := heven
    omega
  · rename_i hodd
    obtain ⟨hfe, hlen⟩ := hfac
    have heven : Even ((2 * X + 1) * f).natDegree := by
      rw [hdeg, Nat.even_add_one]
      exact hodd
    refine ⟨4 * a, (1 / 4) :: cs, by positivity, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · exact hcs c hc
    simp only [heven, ↓reduceIte]
    rw [hdeg]
    refine ⟨?_, ?_⟩
    · rw [hfe, clQuadraticProduct_cons]
      have h4 : C (((4 * a : ℝ)) : ℂ) = 4 * C (a : ℂ) := by
        rw [← map_ofNat C 4, ← C_mul]
        push_cast
        rfl
      have h14 : C (((1 / 4 : ℝ)) : ℂ) * 4 = 1 := by
        rw [← map_ofNat C 4, ← C_mul, ← C_1]
        congr 1
        push_cast
        norm_num
      rw [h4]
      linear_combination (-(C (a : ℂ) * clQuadraticProduct cs)) * h14
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
      simp only [List.length_cons]
      omega

/-- The polynomial `2X + 1` is an SNN CL-polynomial of degree one. -/
private theorem two_mul_X_add_one_props :
    (2 * X + 1 : ℂ[X]).natDegree = 1 ∧ IsCL (2 * X + 1 : ℂ[X]) ∧ IsSNN (2 * X + 1 : ℂ[X]) := by
  refine ⟨natDegree_two_mul_X_add_one, ⟨1, [], one_ne_zero, by simp, ?_⟩, ?_⟩
  · rw [natDegree_two_mul_X_add_one]
    simp only [show ¬ Even 1 by decide, ↓reduceIte]
    exact ⟨by simp [clQuadraticProduct], by simp⟩
  · have h1 : IsSNN (1 : ℂ[X]) := by
      refine ⟨one_ne_zero, fun i hi => ?_⟩
      rw [natDegree_one, Nat.le_zero] at hi
      subst hi
      simp [hStarCoeff]
    simpa using two_mul_X_add_one_preserves_snn 1 h1

/-- `Ω_d ⊆ Ω_{d+1}` (multiply by `2X + 1`). -/
private theorem mem_canonicalLineRootSet_succ {d : ℕ} {z : ℂ}
    (hz : z ∈ canonicalLineRootSet d) : z ∈ canonicalLineRootSet (d + 1) := by
  obtain ⟨hzcl, f, hdeg, hcl, hdia, hroot⟩ := hz
  have hf0 := isCL_ne_zero hcl
  refine ⟨hzcl, (2 * X + 1) * f, by rw [natDegree_two_mul_X_add_one_mul hf0, hdeg],
    isCL_two_mul_X_add_one_mul hcl, hasDiamond_of_isCL_of_isSNN (isCL_two_mul_X_add_one_mul hcl)
      (two_mul_X_add_one_preserves_snn f (isSNN_of_hasDiamond hdia)), ?_⟩
  rw [IsRoot, eval_mul, hroot.eq_zero, mul_zero]

/-! ### Polynomials with real coefficients -/

private theorem eval_map_conj (G : ℝ[X]) (z : ℂ) :
    (G.map Complex.ofRealHom).eval ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((G.map Complex.ofRealHom).eval z) := by
  have h : ∀ w : ℂ, (G.map Complex.ofRealHom).eval w = aeval w G := fun w => by
    rw [aeval_def, eval_map]
    rfl
  rw [h, h]
  exact aeval_algHom_apply Complex.conjAe z G

private theorem isRoot_conj {G : ℝ[X]} {z : ℂ} (h : (G.map Complex.ofRealHom).IsRoot z) :
    (G.map Complex.ofRealHom).IsRoot ((starRingEnd ℂ) z) := by
  rw [IsRoot, eval_map_conj, h.eq_zero, map_zero]

private theorem clQuadraticProduct_replicate (m : ℕ) (c : ℝ) :
    clQuadraticProduct (List.replicate m c) = (X ^ 2 + X + C (c : ℂ)) ^ m := by
  induction m with
  | zero => simp [clQuadraticProduct]
  | succ m ih => rw [List.replicate_succ, clQuadraticProduct_cons, ih]; ring

/-- A real polynomial all of whose complex roots lie on the canonical line is a CL-polynomial. -/
private theorem isCL_map_of_roots_mem_canonicalLine :
    ∀ (n : ℕ) (G : ℝ[X]), G.natDegree = n → G ≠ 0 →
      (∀ z ∈ (G.map Complex.ofRealHom).roots, z ∈ canonicalLine) →
        IsCL (G.map Complex.ofRealHom) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hGn hG0 hline
  have hg0 : G.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hG0
  have hgn : (G.map Complex.ofRealHom).natDegree = n := by rw [natDegree_map]; exact hGn
  by_cases hz : ∃ z ∈ (G.map Complex.ofRealHom).roots, z.im ≠ 0
  · obtain ⟨z, hzr, hzim⟩ := hz
    have hzre : z.re = -(1 / 2) := hline z hzr
    have hroot : (G.map Complex.ofRealHom).IsRoot z := isRoot_of_mem_roots hzr
    have hroot' := isRoot_conj hroot
    have hne : (starRingEnd ℂ) z ≠ z := by
      intro h
      apply hzim
      have := congrArg Complex.im h
      simp only [Complex.conj_im] at this
      linarith
    set c : ℝ := 1 / 4 + z.im ^ 2 with hc
    have hQmap : (X ^ 2 + X + C c : ℝ[X]).map Complex.ofRealHom =
        (X - C z) * (X - C ((starRingEnd ℂ) z)) := by
      have hsum : z + (starRingEnd ℂ) z = -1 := by
        apply Complex.ext <;> simp [hzre]
        norm_num
      have hprod : z * (starRingEnd ℂ) z = ((c : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_apply, hzre, hc]
        push_cast
        ring
      have hexp : (X - C z) * (X - C ((starRingEnd ℂ) z)) =
          X ^ 2 - C (z + (starRingEnd ℂ) z) * X + C (z * (starRingEnd ℂ) z) := by
        rw [C_add, C_mul]
        ring
      rw [hexp, hsum, hprod]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Complex.ofRealHom_eq_coe, map_neg, C_1]
      ring
    have hdvd : (X ^ 2 + X + C c : ℝ[X]).map Complex.ofRealHom ∣ G.map Complex.ofRealHom := by
      rw [hQmap]
      obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr hroot
      have hh' : h.IsRoot ((starRingEnd ℂ) z) := by
        have := hroot'.eq_zero
        rw [hh, eval_mul] at this
        simp only [eval_sub, eval_X, eval_C] at this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
      rw [hh]
      exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hh')
    obtain ⟨H, hH⟩ := (map_dvd_map' Complex.ofRealHom).mp hdvd
    have hH0 : H ≠ 0 := by
      rintro rfl
      exact hG0 (by simpa using hH)
    have hQdeg : (X ^ 2 + X + C c : ℝ[X]).natDegree = 2 := by
      have := congrArg natDegree hQmap
      rw [natDegree_map, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
        natDegree_X_sub_C, natDegree_X_sub_C] at this
      exact this
    have hQ0 : (X ^ 2 + X + C c : ℝ[X]) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hQdeg
      exact absurd hQdeg (by norm_num)
    have hHdeg : H.natDegree = n - 2 := by
      have := congrArg natDegree hH
      rw [natDegree_mul hQ0 hH0, hQdeg, hGn] at this
      omega
    have hn2 : 2 ≤ n := by
      have := congrArg natDegree hH
      rw [natDegree_mul hQ0 hH0, hQdeg, hGn] at this
      omega
    have hgmap : G.map Complex.ofRealHom =
        (X ^ 2 + X + C (c : ℂ)) * H.map Complex.ofRealHom := by
      rw [hH, Polynomial.map_mul]
      simp
    have hlineH : ∀ w ∈ (H.map Complex.ofRealHom).roots, w ∈ canonicalLine := by
      intro w hw
      apply hline w
      rw [hgmap, roots_mul (by rw [← hgmap]; exact hg0)]
      exact Multiset.mem_add.mpr (Or.inr hw)
    obtain ⟨a, cs, ha, hcs, hfac⟩ :=
      ih (n - 2) (by omega) H hHdeg hH0 hlineH
    have hHmdeg : (H.map Complex.ofRealHom).natDegree = n - 2 := by
      rw [natDegree_map]; exact hHdeg
    refine ⟨a, c :: cs, ha, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc]
        nlinarith [sq_nonneg z.im]
      · exact hcs x hx
    rw [hgn]
    rw [hHmdeg] at hfac
    have hpar : Even n ↔ Even (n - 2) := by
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    by_cases heven : Even n
    · simp only [heven, hpar.mp heven, ↓reduceIte] at hfac ⊢
      refine ⟨?_, ?_⟩
      · rw [hgmap, hfac.1, clQuadraticProduct_cons]
        ring
      · simp only [List.length_cons, hfac.2]
        omega
    · have hodd' : ¬ Even (n - 2) := fun h => heven (hpar.mpr h)
      simp only [heven, hodd', ↓reduceIte] at hfac ⊢
      refine ⟨?_, ?_⟩
      · rw [hgmap, hfac.1, clQuadraticProduct_cons]
        ring
      · simp only [List.length_cons, hfac.2]
        omega
  · push Not at hz
    have hcard : Multiset.card (G.map Complex.ofRealHom).roots = n := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hgn]
    have hroots : (G.map Complex.ofRealHom).roots = Multiset.replicate n (-(1 / 2) : ℂ) := by
      rw [Multiset.eq_replicate]
      refine ⟨hcard, fun b hb => ?_⟩
      apply Complex.ext
      · rw [show ((-(1 / 2) : ℂ)).re = -(1 / 2) by norm_num]
        exact hline b hb
      · simpa using hz b hb
    have hfactor : G.map Complex.ofRealHom =
        C ((G.leadingCoeff : ℝ) : ℂ) * (X + C (1 / 2 : ℂ)) ^ n := by
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := G.map Complex.ofRealHom))]
      rw [hroots, leadingCoeff_map, Multiset.map_replicate, Multiset.prod_replicate]
      congr 2
      rw [map_neg, sub_neg_eq_add]
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG0
    have hsq : (X + C (1 / 2 : ℂ)) ^ 2 = X ^ 2 + X + C (((1 / 4 : ℝ)) : ℂ) := by
      apply Polynomial.funext
      intro x
      simp only [eval_pow, eval_add, eval_X, eval_C]
      push_cast
      ring
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · refine ⟨G.leadingCoeff, List.replicate m (1 / 4), hlc, by simp, ?_⟩
      rw [hgn]
      simp only [even_two_mul, ↓reduceIte]
      refine ⟨?_, by simp⟩
      rw [hfactor, clQuadraticProduct_replicate, pow_mul, hsq]
    · refine ⟨G.leadingCoeff / 2, List.replicate m (1 / 4), by positivity, by simp, ?_⟩
      rw [hgn]
      simp only [Nat.not_even_bit1, ↓reduceIte]
      refine ⟨?_, by simp; omega⟩
      rw [hfactor, clQuadraticProduct_replicate, ← hsq, ← pow_mul]
      apply Polynomial.funext
      intro x
      simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_ofNat, eval_one]
      push_cast
      rw [pow_succ]
      ring

/-! ### Polynomials with all roots on the canonical line -/

/-- A polynomial whose roots all lie on the canonical line, evaluated at `-1/2 + s i`. -/
private theorem eval_of_roots_mem_canonicalLine {g : ℂ[X]}
    (hline : ∀ r ∈ g.roots, r ∈ canonicalLine) (s : ℝ) :
    g.eval ⟨-(1 / 2), s⟩ = g.leadingCoeff * Complex.I ^ g.natDegree *
      (((g.roots.map fun r => s - r.im).prod : ℝ) : ℂ) := by
  have hcard : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, mul_assoc]
  congr 1
  have hfac : ∀ r ∈ g.roots, ((fun p : ℂ[X] => p.eval (⟨-(1 / 2), s⟩ : ℂ)) ∘
      fun a => X - C a) r = Complex.I * ((s - r.im : ℝ) : ℂ) := by
    intro r hr
    have hre : r.re = -(1 / 2) := hline r hr
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    apply Complex.ext <;> simp [hre]
  rw [Multiset.map_congr rfl hfac, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, hcard]
  congr 1
  rw [← Complex.ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
  rfl

/-! ### The symmetric basis polynomial `p^d_0` -/

private def realFalling (d : ℕ) (n : ℝ) : ℝ[X] := ∏ j ∈ Finset.range d, (X + C (n - j))

private def pReal (d : ℕ) : ℝ[X] := realFalling d d + realFalling d 0

private theorem realFalling_monic (d : ℕ) (n : ℝ) : (realFalling d n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

private theorem realFalling_natDegree (d : ℕ) (n : ℝ) : (realFalling d n).natDegree = d := by
  rw [realFalling, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private theorem realFalling_coeff (d : ℕ) (n : ℝ) : (realFalling d n).coeff d = 1 := by
  have h := (realFalling_monic d n).coeff_natDegree
  rwa [realFalling_natDegree] at h

private theorem pReal_coeff (d : ℕ) : (pReal d).coeff d = 2 := by
  rw [pReal, coeff_add, realFalling_coeff, realFalling_coeff]
  norm_num

private theorem pReal_natDegree (d : ℕ) : (pReal d).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_add_le _ _).trans (by rw [realFalling_natDegree, realFalling_natDegree, max_self]))
    (by rw [pReal_coeff]; norm_num)

private theorem pReal_ne_zero (d : ℕ) : pReal d ≠ 0 := by
  intro h
  have := pReal_coeff d
  rw [h, coeff_zero] at this
  norm_num at this

private theorem pBasis_zero_eq_map {d : ℕ} (hd : 0 < d) :
    pBasis d 0 = (pReal d).map Complex.ofRealHom := by
  rw [pBasis_zero_eq_falling_products d hd, pReal, realFalling, realFalling]
  simp only [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ => ?_ <;> push_cast <;> ring_nf

private theorem pBasis_zero_natDegree {d : ℕ} (hd : 0 < d) : (pBasis d 0).natDegree = d := by
  rw [pBasis_zero_eq_map hd, natDegree_map, pReal_natDegree]

private theorem pBasis_zero_leadingCoeff {d : ℕ} (hd : 0 < d) : (pBasis d 0).leadingCoeff = 2 := by
  rw [pBasis_zero_eq_map hd, leadingCoeff_map, leadingCoeff, pReal_natDegree, pReal_coeff]
  norm_num

private theorem pBasis_zero_ne_zero {d : ℕ} (hd : 0 < d) : pBasis d 0 ≠ 0 := by
  rw [pBasis_zero_eq_map hd]
  exact Polynomial.map_ne_zero (pReal_ne_zero d)

/-- The h-star sum with a prescribed degree, linear in the polynomial. -/
private def hStarAt (n : ℕ) (f : ℂ[X]) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (i + 1), (-1 : ℂ) ^ j * (Nat.choose (n + 1) j : ℂ) * f.eval (i - j : ℂ)

private theorem hStarCoeff_eq_hStarAt (f : ℂ[X]) (i : ℕ) :
    hStarCoeff f i = hStarAt f.natDegree f i := rfl

private theorem hStarAt_add (n : ℕ) (f g : ℂ[X]) (i : ℕ) :
    hStarAt n (f + g) i = hStarAt n f i + hStarAt n g i := by
  simp only [hStarAt, eval_add, mul_add, Finset.sum_add_distrib]

private theorem hStarAt_C_mul (n : ℕ) (c : ℂ) (f : ℂ[X]) (i : ℕ) :
    hStarAt n (C c * f) i = c * hStarAt n f i := by
  simp only [hStarAt, eval_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem complexBinomialPolynomial_natDegree (u : ℤ) (n : ℕ) :
    (complexBinomialPolynomial u n).natDegree = n := by
  rw [complexBinomialPolynomial, smul_eq_C_mul,
    natDegree_C_mul (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)),
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The h-star coefficients of `p^d_0` are `d!` at `0` and at `d`, and `0` otherwise. -/
private theorem pBasis_zero_isSNN {d : ℕ} (hd : 0 < d) : IsSNN (pBasis d 0) := by
  have hfact : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have heq : pBasis d 0 = C (d.factorial : ℂ) *
      (complexBinomialPolynomial ((d : ℤ) - (0 : ℕ)) d +
        complexBinomialPolynomial ((d : ℤ) - (d : ℕ)) d) := by
    rw [pBasis_zero_eq_falling_products d hd, complexBinomialPolynomial,
      complexBinomialPolynomial, smul_eq_C_mul, smul_eq_C_mul, mul_add, ← mul_assoc,
      ← mul_assoc, ← C_mul, mul_inv_cancel₀ hfact, C_1, one_mul, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring_nf
  refine ⟨pBasis_zero_ne_zero hd, fun i _ => ?_⟩
  rw [hStarCoeff_eq_hStarAt, pBasis_zero_natDegree hd, heq, hStarAt_C_mul, hStarAt_add]
  have h1 : hStarAt d (complexBinomialPolynomial ((d : ℤ) - (0 : ℕ)) d) i =
      if i = 0 then 1 else 0 := by
    rw [← hStarCoeff_complexBinomialPolynomial d 0 i (Nat.zero_le d), hStarCoeff_eq_hStarAt,
      complexBinomialPolynomial_natDegree]
  have h2 : hStarAt d (complexBinomialPolynomial ((d : ℤ) - (d : ℕ)) d) i =
      if i = d then 1 else 0 := by
    rw [← hStarCoeff_complexBinomialPolynomial d d i le_rfl, hStarCoeff_eq_hStarAt,
      complexBinomialPolynomial_natDegree]
  rw [h1, h2]
  constructor <;> split_ifs <;> simp [Complex.mul_re, Complex.mul_im]

/-! ### Interlacing -/

private theorem listInterlaces_getElem {α : Type*} {r : α → α → Prop} :
    ∀ (as bs : List α), ListInterlaces r as bs →
      bs.length = as.length + 1 ∧
        ∀ (k : ℕ) (hk : k < as.length) (hk' : k < bs.length), r bs[k] as[k]
  | [], [_], _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | [], [], h => by simp [ListInterlaces] at h
  | [], _ :: _ :: _, h => by simp [ListInterlaces] at h
  | _ :: _, [], h => by simp [ListInterlaces] at h
  | _ :: _, [_], h => by simp [ListInterlaces] at h
  | a :: as, b :: b' :: bs, h => by
    simp only [ListInterlaces] at h
    obtain ⟨hba, -, hrest⟩ := h
    obtain ⟨hlen, hget⟩ := listInterlaces_getElem as (b' :: bs) hrest
    refine ⟨by simp [hlen], fun k hk hk' => ?_⟩
    cases k with
    | zero => exact hba
    | succ k =>
      exact hget k (by simpa using hk) (by simpa using hk')

/-! ### Attaining the points of the segment -/

private theorem two_mul_X_add_one_leadingCoeff : (2 * X + 1 : ℂ[X]).leadingCoeff = 2 := by
  rw [leadingCoeff, natDegree_two_mul_X_add_one]
  simp [coeff_one, coeff_X]

private theorem pBasis_one_zero' : pBasis 1 0 = 2 * X + 1 := by
  simp [pBasis, bBasis]
  ring

/-- The step of the induction: a point of the canonical line above every root of `p^d_0` and at
most the height of a root of `p^{d+1}_0` is a root of `p^{d+1}_0 + w (2X + 1) p^d_0` for some
`w ≥ 0`. -/
private theorem mem_of_perturbation {d : ℕ} (hd : 0 < d) {z : ℂ}
    (hz : (pBasis (d + 1) 0).IsRoot z) {s : ℝ} (hsz : s ≤ z.im)
    (habove : ∀ y : ℂ, (pBasis d 0).IsRoot y → y.im < s) :
    (⟨-(1 / 2), s⟩ : ℂ) ∈ canonicalLineRootSet (d + 1) := by
  have hd1 : 0 < d + 1 := by omega
  obtain ⟨hp0, hq0, -, as, bs, has, hbs, -, -, hasCL, hbsCL, -, hbssort, hint⟩ :=
    pBasis_zero_interlaces_succ d hd
  have hlineP : ∀ r ∈ (pBasis d 0).roots, r ∈ canonicalLine := fun r hr =>
    hasCL r (by rw [← has] at hr; exact hr)
  have hlineQ : ∀ r ∈ (pBasis (d + 1) 0).roots, r ∈ canonicalLine := fun r hr =>
    hbsCL r (by rw [← hbs] at hr; exact hr)
  -- `s > 0`: the roots of `p^d_0` are symmetric under conjugation.
  have hspos : 0 < s := by
    have hdegP : 0 < (pBasis d 0).degree := by
      rw [degree_eq_natDegree hp0, pBasis_zero_natDegree hd]
      exact_mod_cast hd
    obtain ⟨y, hy⟩ := Complex.exists_root hdegP
    have hy' : (pBasis d 0).IsRoot ((starRingEnd ℂ) y) := by
      rw [pBasis_zero_eq_map hd] at hy ⊢
      exact isRoot_conj hy
    have h1 := habove y hy
    have h2 := habove _ hy'
    simp only [Complex.conj_im] at h2
    linarith
  set P2 : ℝ := ((pBasis d 0).roots.map fun r => s - r.im).prod with hP2def
  set P1 : ℝ := ((pBasis (d + 1) 0).roots.map fun r => s - r.im).prod with hP1def
  have hP2 : 0 < P2 := by
    apply Multiset.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    linarith [habove r (isRoot_of_mem_roots hr)]
  have hP1 : P1 ≤ 0 := by
    have hP1eq : P1 = (bs.map fun r => s - r.im).prod := by
      rw [hP1def, ← hbs, Multiset.map_coe, Multiset.prod_coe]
    obtain ⟨hlen, hget⟩ := listInterlaces_getElem as bs hint
    have hbsne : bs ≠ [] := by
      intro h
      simp [h] at hlen
    rw [hP1eq, ← List.dropLast_append_getLast hbsne, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    apply mul_nonpos_of_nonneg_of_nonpos
    · apply le_of_lt
      apply List.prod_pos
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_dropLast]
      have hk' : k < as.length := by
        simp only [List.length_dropLast] at hk
        omega
      have hba := hget k hk' (by omega)
      have hroot : (pBasis d 0).IsRoot as[k] :=
        isRoot_of_mem_roots (by rw [← has]; exact Multiset.mem_coe.mpr (List.getElem_mem hk'))
      linarith [habove _ hroot]
    · have hzmem : z ∈ bs := by
        rw [← Multiset.mem_coe, hbs]
        exact (mem_roots hq0).mpr hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzmem
      rw [List.getLast_eq_getElem]
      have hle : bs[j].im ≤ bs[bs.length - 1].im := by
        rcases (show j = bs.length - 1 ∨ j < bs.length - 1 by omega) with h | h
        · simp only [h, le_refl]
        · exact List.pairwise_iff_getElem.mp hbssort j (bs.length - 1) hj (by omega) h
      linarith
  set w : ℝ := -P1 / (2 * s * P2) with hwdef
  have hw : 0 ≤ w := div_nonneg (neg_nonneg.mpr hP1) (by positivity)
  have hwP : P1 + 2 * w * s * P2 = 0 := by
    rw [hwdef]
    field_simp
    ring
  set q : ℂ[X] := pBasis (d + 1) 0 + C (w : ℂ) * (2 * X + 1) * pBasis d 0 with hqdef
  have hqmap : q = (pReal (d + 1) + C w * (2 * X + 1) * pReal d).map Complex.ofRealHom := by
    rw [hqdef, pBasis_zero_eq_map hd, pBasis_zero_eq_map hd1]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have hBdeg : ((2 * X + 1) * pBasis d 0).natDegree = d + 1 := by
    rw [natDegree_two_mul_X_add_one_mul hp0, pBasis_zero_natDegree hd]
  have hBlead : ((2 * X + 1) * pBasis d 0).leadingCoeff = 4 := by
    rw [leadingCoeff_mul, two_mul_X_add_one_leadingCoeff, pBasis_zero_leadingCoeff hd]
    norm_num
  have hqassoc : q = pBasis (d + 1) 0 + C (w : ℂ) * ((2 * X + 1) * pBasis d 0) := by
    rw [hqdef, mul_assoc]
  have hqdeg : q.natDegree = d + 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [hqassoc]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [pBasis_zero_natDegree hd1]
      · exact (natDegree_C_mul_le _ _).trans hBdeg.le
    · rw [hqassoc, coeff_add, coeff_C_mul]
      have h1 : (pBasis (d + 1) 0).coeff (d + 1) = 2 := by
        have h := pBasis_zero_leadingCoeff hd1
        rwa [leadingCoeff, pBasis_zero_natDegree hd1] at h
      have h2 : ((2 * X + 1) * pBasis d 0).coeff (d + 1) = 4 := by
        have h := hBlead
        rwa [leadingCoeff, hBdeg] at h
      rw [h1, h2]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hqdeg
    omega
  have hqline : ∀ r ∈ q.roots, r ∈ canonicalLine := by
    rcases hw.eq_or_lt with hw0 | hwpos
    · have hq : q = pBasis (d + 1) 0 := by
        rw [hqdef, ← hw0]
        simp
      rw [hq]
      exact hlineQ
    · obtain ⟨-, -, -, -, bs', -, hbs', -, -, -, hbsCL', -⟩ :=
        pBasis_zero_interlaces_perturbation d hd w hwpos
      intro r hr
      exact hbsCL' r (by rw [hqdef, ← hbs'] at hr; exact hr)
  have hcl : IsCL q := by
    rw [hqmap]
    refine isCL_map_of_roots_mem_canonicalLine _ _ rfl ?_ ?_
    · intro h
      apply hq0
      rw [hqmap, h, Polynomial.map_zero]
    · rw [← hqmap]
      exact hqline
  have hsnn : IsSNN q := by
    rcases hw.eq_or_lt with hw0 | hwpos
    · have hq : q = pBasis (d + 1) 0 := by
        rw [hqdef, ← hw0]
        simp
      rw [hq]
      exact pBasis_zero_isSNN hd1
    · have hA := pBasis_zero_isSNN hd1
      have hB := two_mul_X_add_one_preserves_snn _ (pBasis_zero_isSNN hd)
      refine ⟨hq0, fun i hi => ?_⟩
      rw [hqdeg] at hi
      have hA' := hA.2 i (by rw [pBasis_zero_natDegree hd1]; exact hi)
      have hB' := hB.2 i (by rw [hBdeg]; exact hi)
      rw [hStarCoeff_eq_hStarAt, hqdeg, hqassoc, hStarAt_add, hStarAt_C_mul]
      rw [hStarCoeff_eq_hStarAt, pBasis_zero_natDegree hd1] at hA'
      rw [hStarCoeff_eq_hStarAt, hBdeg] at hB'
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, hA'.2, hB'.2]
      constructor
      · nlinarith [hA'.1, hB'.1]
      · ring
  refine ⟨show (⟨-(1 / 2), s⟩ : ℂ).re = -(1 / 2) from rfl, q, hqdeg, hcl,
    hasDiamond_of_isCL_of_isSNN hcl hsnn, ?_⟩
  have hlin : 2 * (⟨-(1 / 2), s⟩ : ℂ) + 1 = 2 * (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hwP' : (P1 : ℂ) + 2 * (w : ℂ) * (s : ℂ) * (P2 : ℂ) = 0 := by exact_mod_cast hwP
  rw [IsRoot, hqdef, eval_add, eval_mul, eval_mul, eval_C, eval_add, eval_mul, eval_ofNat,
    eval_X, eval_one, hlin, eval_of_roots_mem_canonicalLine hlineQ,
    eval_of_roots_mem_canonicalLine hlineP, pBasis_zero_natDegree hd1,
    pBasis_zero_natDegree hd, pBasis_zero_leadingCoeff hd1,
    pBasis_zero_leadingCoeff hd, ← hP1def, ← hP2def, pow_succ]
  linear_combination (2 * Complex.I ^ d * Complex.I) * hwP'

/-- Every point of the canonical line between `-1/2` and a root of `p^d_0` lies in `Ω_d`. -/
private theorem mem_of_le_root (d : ℕ) (hd : 1 ≤ d) : ∀ z : ℂ, (pBasis d 0).IsRoot z →
    ∀ s : ℝ, 0 ≤ s → s ≤ z.im → (⟨-(1 / 2), s⟩ : ℂ) ∈ canonicalLineRootSet d := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro z hz s hs0 hsz
    rw [pBasis_one_zero'] at hz
    have hzim : z.im = 0 := by
      have h := congrArg Complex.im hz.eq_zero
      simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one, Complex.add_im,
        Complex.mul_im, Complex.one_im, Complex.zero_im] at h
      norm_num at h
      exact h
    have hs : s = 0 := by linarith
    subst hs
    obtain ⟨h1, h2, h3⟩ := two_mul_X_add_one_props
    refine ⟨rfl, 2 * X + 1, h1, h2, hasDiamond_of_isCL_of_isSNN h2 h3, ?_⟩
    rw [IsRoot, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    apply Complex.ext <;> norm_num
  | succ d hd ih =>
    intro z hz s hs0 hsz
    by_cases hA : ∃ y : ℂ, (pBasis d 0).IsRoot y ∧ s ≤ y.im
    · obtain ⟨y, hy, hsy⟩ := hA
      exact mem_canonicalLineRootSet_succ (ih y hy s hs0 hsy)
    · push Not at hA
      exact mem_of_perturbation (by omega) hz hsz hA

/-! ### The bound and the symmetry -/

/-- Points of `Ω_d` lie no higher than the roots of `p^d_0` (Theorem 4 of the source). -/
private theorem abs_im_le_of_mem {d : ℕ} {T : ℝ}
    (hT : ∀ y : ℂ, (pBasis d 0).IsRoot y → |y.im| ≤ T) {z : ℂ}
    (hz : z ∈ canonicalLineRootSet d) : |z.im| ≤ T := by
  obtain ⟨hzcl, f, hdeg, hcl, hdia, hroot⟩ := hz
  have hf0 := isCL_ne_zero hcl
  have h1 : z ∈ clspan f := subset_convexHull ℝ _ ⟨(mem_roots hf0).mpr hroot, hzcl⟩
  have h2 := clspan_subset_clspan_pBasis_zero f hcl (isSNN_of_hasDiamond hdia) h1
  rw [hdeg] at h2
  have hconv : Convex ℝ {w : ℂ | |w.im| ≤ T} := by
    have : {w : ℂ | |w.im| ≤ T} = Complex.imLm ⁻¹' Set.Icc (-T) T := by
      ext w
      simp [abs_le]
    rw [this]
    exact (convex_Icc (-T) T).linear_preimage Complex.imLm
  exact convexHull_min (s := {w | w ∈ (pBasis d 0).roots ∧ w ∈ canonicalLine})
    (fun w hw => hT w (isRoot_of_mem_roots hw.1)) hconv h2

private theorem isCL_exists_real {f : ℂ[X]} (hf : IsCL f) :
    ∃ F : ℝ[X], f = F.map Complex.ofRealHom := by
  have hQ : ∀ cs : List ℝ, ∃ Q : ℝ[X], clQuadraticProduct cs = Q.map Complex.ofRealHom := by
    intro cs
    induction cs with
    | nil => exact ⟨1, by simp [clQuadraticProduct]⟩
    | cons c cs ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨(X ^ 2 + X + C c) * Q, by rw [clQuadraticProduct_cons, hQ]; simp⟩
  obtain ⟨a, cs, -, -, hfac⟩ := hf
  obtain ⟨Q, hQe⟩ := hQ cs
  split at hfac
  · exact ⟨C a * Q, by rw [hfac.1, hQe]; simp⟩
  · exact ⟨C a * (2 * X + 1) * Q, by rw [hfac.1, hQe]; simp⟩

/-- `Ω_d` is closed under complex conjugation. -/
private theorem conj_mem {d : ℕ} {z : ℂ} (hz : z ∈ canonicalLineRootSet d) :
    (starRingEnd ℂ) z ∈ canonicalLineRootSet d := by
  obtain ⟨hzcl, f, hdeg, hcl, hdia, hroot⟩ := hz
  obtain ⟨F, rfl⟩ := isCL_exists_real hcl
  exact ⟨by simpa [canonicalLine] using hzcl, _, hdeg, hcl, hdia, isRoot_conj hroot⟩

end CanonicalLineRootSet

open CanonicalLineRootSet in
/-- **The set of attainable canonical-line roots is connected.** For every positive integer $d$,
the set $\Omega_d$ of canonical-line roots of degree-$d$ CL-polynomials satisfying
$(\diamondsuit)$ is a nonempty connected subset of $\mathbb{C}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 6.
-/
public theorem canonicalLineRootSet_isConnected (d : ℕ) (hd : 0 < d) :
    IsConnected (canonicalLineRootSet d) := by
  have hpt : Continuous (fun t : ℝ => (⟨-(1 / 2), t⟩ : ℂ)) := by
    have h : (fun t : ℝ => (⟨-(1 / 2), t⟩ : ℂ)) =
        fun t : ℝ => ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp
    rw [h]
    fun_prop
  obtain ⟨T, hT0, hTroot, hTall⟩ : ∃ T : ℝ, 0 ≤ T ∧ (pBasis d 0).IsRoot ⟨-(1 / 2), T⟩ ∧
      ∀ y : ℂ, (pBasis d 0).IsRoot y → |y.im| ≤ T := by
    rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
    · refine ⟨0, le_rfl, ?_, fun y hy => ?_⟩
      · rw [pBasis_one_zero', IsRoot, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        apply Complex.ext <;> norm_num
      · rw [pBasis_one_zero'] at hy
        have h := congrArg Complex.im hy.eq_zero
        simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one, Complex.add_im,
          Complex.mul_im, Complex.one_im, Complex.zero_im] at h
        norm_num at h
        simp [h]
    · obtain ⟨t, ht, hroot, -, hall⟩ := pBasis_zero_maximal_root_height d hd2
      exact ⟨t, ht.le, hroot, fun y hy => (hall y hy).2⟩
  have heq : canonicalLineRootSet d = (fun t : ℝ => (⟨-(1 / 2), t⟩ : ℂ)) '' Set.Icc (-T) T := by
    ext z
    constructor
    · intro hz
      refine ⟨z.im, abs_le.mp (abs_im_le_of_mem hTall hz), ?_⟩
      apply Complex.ext
      · exact hz.1.symm
      · rfl
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rcases le_or_gt 0 t with ht | ht
      · exact mem_of_le_root d hd _ hTroot t ht ht2
      · have h := conj_mem (mem_of_le_root d hd _ hTroot (-t) (by linarith) (by linarith))
        have hc : (starRingEnd ℂ) (⟨-(1 / 2), -t⟩ : ℂ) = ⟨-(1 / 2), t⟩ := by
          apply Complex.ext <;> simp
        rwa [hc] at h
  rw [heq]
  exact (isConnected_Icc (by linarith)).image _ hpt.continuousOn

end

end MetaMathlibExt
