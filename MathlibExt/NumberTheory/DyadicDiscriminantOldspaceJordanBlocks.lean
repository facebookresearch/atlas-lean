/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic

/-!
# The dyadic oldspace of the modular discriminant
-/

namespace CuspForm
open CongruenceSubgroup UpperHalfPlane Polynomial Submodule
open scoped ModularForm MatrixGroups
private noncomputable abbrev t (n : ℕ) : ℂ :=
  PowerSeries.coeff n (qExpansion 1 ModularForm.discriminant)

private noncomputable abbrev scaled (a : ℕ → ℂ) (j n : ℕ) : ℂ :=
  if 2 ^ j ∣ n then a (n / 2 ^ j) else 0

private lemma shift (a : ℕ → ℂ) (j n : ℕ) : scaled a (j + 1) (2 * n) = scaled a j n := by
  simp [scaled, pow_succ', Nat.mul_dvd_mul_iff_left, Nat.mul_div_mul_left]

private lemma independent {M : Type*} [AddCommGroup M] [Module ℂ M] {s : ℕ}
    (F : Fin s → M) (q : M →ₗ[ℂ] ℕ → ℂ) (data : ∀ i n, q (F i) n = scaled t i n) :
    LinearIndependent ℂ F := by
  classical
  apply Fintype.linearIndependent_iff.mpr; intro a eq i
  have induct (n : ℕ) (hn : n < s) : a ⟨n, hn⟩ = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have g := congrArg (fun f : M => q f (2 ^ n)) eq
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at g
      rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin s)] at g
      · rw [data] at g
        simpa [scaled, t, ModularForm.discriminant_qExpansion_coeff_one] using g
      · intro j _ ne; rcases lt_trichotomy j.val n with lt | eq | gt
        · rw [ih j.val lt j.isLt, zero_mul]
        · exact (ne (Fin.ext eq)).elim
        · have h : ¬2 ^ j.val ∣ 2 ^ n := fun dv =>
            (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) gt))
              (Nat.le_of_dvd (by positivity) dv)
          rw [data]; simp [scaled, h]
      · simp
  exact induct i.val i.isLt

private noncomputable abbrev pol (s : ℕ) : ℂ[X] :=
  X ^ s * (X ^ 2 + Polynomial.C 24 * X + Polynomial.C 2048)

private lemma monicPol (s : ℕ) : (pol s).Monic ∧ (pol s).natDegree = s + 2 := by
  have h :
    (X ^ 2 + Polynomial.C 24 * X + Polynomial.C 2048 : ℂ[X]).Monic ∧
      (X ^ 2 + Polynomial.C 24 * X + Polynomial.C 2048 : ℂ[X]).natDegree = 2 := by
    constructor
    · apply monic_of_natDegree_le_of_coeff_eq_one 2 <;> compute_degree!
    · compute_degree!
  exact
    ⟨(monic_X_pow s).mul h.1, by
      rw [pol, natDegree_mul (pow_ne_zero _ X_ne_zero) h.1.ne_zero, natDegree_X_pow, h.2]⟩

private lemma cannotKill {W : Type*} [AddCommGroup W] [Module ℂ W] {N : ℕ}
    (U : Module.End ℂ W) (v : W)
    (li : LinearIndependent ℂ (fun i : Fin N => (U ^ i.val) v)) (P : ℂ[X])
    (lt : P.degree < N) (kill : (aeval U P) v = 0) : P = 0 := by
  classical
  have h : ∑ i : Fin N, P.coeff i.val • (U ^ i.val) v = 0 := by
    rw [Polynomial.sum_fin (fun n (b : ℂ) => b • (U ^ n) v) (by simp) lt, ←
      aeval_endomorphism]
    exact kill
  have z := Fintype.linearIndependent_iff.mp li (fun i : Fin N => P.coeff i.val) h; ext n
  by_cases hn : n < N
  · simpa using z ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt.trans_le (by exact_mod_cast Nat.le_of_not_gt hn)),
      coeff_zero]

private lemma characteristic {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (s : ℕ) (U : Module.End ℂ W) (v : W)
    (size : Module.finrank ℂ W = s + 2)
    (li : LinearIndependent ℂ (fun i : Fin (s + 2) => (U ^ i.val) v))
    (kill : (aeval U (pol s)) v = 0) : U.charpoly = pol s ∧ minpoly ℂ U = pol s := by
  have dm : U.charpoly.natDegree = s + 2 := U.charpoly_natDegree.trans size
  obtain ⟨mon, deg⟩ := monicPol s
  have eq : U.charpoly.degree = (pol s).degree := by
    rw [degree_eq_natDegree U.charpoly_monic.ne_zero, degree_eq_natDegree mon.ne_zero, dm,
      deg]
  have lt : (U.charpoly - pol s).degree < ((s + 2 : ℕ) : WithBot ℕ) := by
    rw [← dm, ← degree_eq_natDegree U.charpoly_monic.ne_zero]
    exact degree_sub_lt_left eq U.charpoly_monic.ne_zero (U.charpoly_monic.trans mon.symm)
  have char : U.charpoly = pol s :=
    sub_eq_zero.mp
      (cannotKill U v li _ lt
        (by
          rw [map_sub, LinearMap.sub_apply, U.aeval_self_charpoly, LinearMap.zero_apply,
            kill, sub_zero]))
  have monMin := (minpoly.monic (LinearMap.isIntegral U))
  have lower : s + 2 ≤ (minpoly ℂ U).natDegree := by
    by_contra h; apply monMin.ne_zero
    apply cannotKill U v li
    · rw [degree_eq_natDegree monMin.ne_zero]; exact_mod_cast Nat.lt_of_not_ge h
    · rw [minpoly.aeval, LinearMap.zero_apply]
  exact
    ⟨char,
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le monMin U.charpoly_monic
            U.minpoly_dvd_charpoly (dm.trans_le lower)).symm.trans
        char⟩

private abbrev last (s : ℕ) : Fin (s + 2) :=
  ⟨s + 1, by omega⟩

private lemma orbit {W : Type*} [AddCommGroup W] [Module ℂ W] {s : ℕ}
    (F : Fin (s + 2) → W) (U : Module.End ℂ W)
    (shifted : ∀ (i : ℕ) (h : i + 1 < s + 2), U (F ⟨i + 1, h⟩) = F ⟨i, by omega⟩) (n : ℕ)
    (hn : n ≤ s + 1) : (U ^ n) (F (last s)) = F ⟨s + 1 - n, by omega⟩ := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
    let j := s + 1 - (n + 1)
    have eq : (⟨s + 1 - n, by omega⟩ : Fin (s + 2)) = ⟨j + 1, by dsimp [j]; omega⟩ :=
      Fin.ext (by dsimp [j]; omega)
    rw [eq]; exact shifted j _

private lemma block {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {s : ℕ} (U : Module.End ℂ W) (F : Fin (s + 2) → W) (li : LinearIndependent ℂ F)
    (size : Module.finrank ℂ W = s + 2)
    (first : U (F 0) = (-24 : ℂ) • F 0 - (2048 : ℂ) • F 1)
    (step : ∀ (i : ℕ) (h : i + 1 < s + 2), U (F ⟨i + 1, h⟩) = F ⟨i, by omega⟩) :
    U.charpoly = pol s ∧
      minpoly ℂ U = pol s ∧
        (∀ i : Fin (s + 2), (U ^ i.val) (F (last s)) = F i.rev) ∧
          (s = 2 → ∃ x : W, U x ≠ 0 ∧ U (U x) = 0) := by
  let v := F (last s)
  have o (n : ℕ) (hn : n ≤ s + 1) : (U ^ n) v = F ⟨s + 1 - n, by omega⟩ :=
    orbit F U step n hn
  have path (i : Fin (s + 2)) : (U ^ i.val) v = F i.rev := by
    rw [o _ (by omega)]
    congr 1; apply Fin.ext; simp [Fin.rev]
  have ind : LinearIndependent ℂ (fun i : Fin (s + 2) => (U ^ i.val) v) := by
    simpa only [path, Function.comp_def] using (li.comp Fin.rev Fin.rev_injective)
  have at0 : (U ^ (s + 1)) v = F 0 := by rw [o _ (by omega)]; congr 1; apply Fin.ext; simp
  have at1 : (U ^ s) v = F 1 := by rw [o _ (by omega)]; congr 1; apply Fin.ext; simp
  have at2 : (U ^ (s + 2)) v = (-24 : ℂ) • F 0 - (2048 : ℂ) • F 1 := by
    rw [pow_succ', mul_apply_eq_comp, at0, first]
  have annih : (aeval U (pol s)) v = 0 := by
    have eq :
      pol s = X ^ (s + 2) + Polynomial.C 24 * X ^ (s + 1) + Polynomial.C 2048 * X ^ s :=
      by simp only [pol, pow_add]; ring
    rw [eq]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, LinearMap.add_apply,
      mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, at0, at1, at2]
    module
  obtain ⟨ch, mi⟩ := characteristic s U v size ind annih; refine ⟨ch, mi, path, ?_⟩
  rintro rfl
  let Q : ℂ[X] := X ^ 2 + Polynomial.C 24 * X + Polynomial.C 2048; let x := aeval U Q v
  refine ⟨x, ?_, ?_⟩
  · intro h; have z : ((aeval U (X * Q)) v) = 0 := by simpa [x] using h
    have small : (X * Q).degree < ((2 + 2 : ℕ) : WithBot ℕ) := by
      dsimp [Q]
      compute_degree!
    have zero := cannotKill U v ind _ small z
    have cc := congrArg (fun p : ℂ[X] => p.coeff 3) zero
    norm_num [Q, mul_add, Polynomial.coeff_X_mul] at cc
  · change ((U * U) * (aeval U Q)) v = 0
    simpa only [pol, Q, map_mul, map_pow, aeval_X, pow_two] using annih

private lemma stable {M : Type*} [AddCommGroup M] [Module ℂ M] {s : ℕ}
    (F : Fin (s + 2) → M) (U : Module.End ℂ M)
    (first : U (F 0) = (-24 : ℂ) • F 0 - (2048 : ℂ) • F 1)
    (step : ∀ (i : ℕ) (h : i + 1 < s + 2), U (F ⟨i + 1, h⟩) = F ⟨i, by omega⟩) :
    ∀ x ∈ span ℂ (Set.range F), U x ∈ span ℂ (Set.range F) := by
  let S := span ℂ (Set.range F)
  have mem (i : Fin (s + 2)) : F i ∈ S := subset_span ⟨i, rfl⟩; change S ≤ S.comap U
  apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; change U (F i) ∈ S; obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    rw [show (⟨0, hi⟩ : Fin (s + 2)) = 0 from rfl, first]
    exact S.sub_mem (S.smul_mem _ (mem 0)) (S.smul_mem _ (mem 1))
  | succ j => rw [step j hi]; exact mem _

/-- **The dyadic Hecke operator on oldforms generated by the discriminant.**
At level $2^r$, $r\ge1$, take the oldspace spanned by the discriminant evaluated at
$2^j z$, for $0\le j\le r$, with no scaling factor. These forms are independent.
The bad-prime Hecke operator sends each rescaling after the first to its predecessor; it sends the
first to minus 24 times itself minus 2048 times the second. The last vector is cyclic. The
characteristic and minimal polynomials on this space are both $X^{r-1}(X^2+24X+2048)$. The two
nonzero roots are $-12\pm4i\sqrt{119}$. At level eight the generalized zero eigenspace has one
Jordan block of size two.

The inputs are the degeneracy maps with their usual Fourier expansions, the linear
injective Fourier expansion at infinity, the normalization of the bad-prime operator
which takes the coefficient at twice each index, and the level-one discriminant Hecke
relation with second coefficient $-24$. No assertion is made that these oldforms span
the whole cusp space at that level.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31, §4, Theorem 4.21 and the coefficients on pp. 57–58; §5, Example 5.7, p. 69,
the coefficient formula on pp. 74–75, and the bad-prime operators on pp. 84–85.
The cyclic form at dyadic levels is a deduction. -/
public theorem dyadic_discriminant_oldspace_jordan_blocks (s : ℕ) :
    let V := CuspForm (Gamma0 (2 ^ (s + 1))) 12
    let a (n : ℕ) := PowerSeries.coeff n (qExpansion 1 ModularForm.discriminant)
    let P : ℂ[X] := X ^ s * (X ^ 2 + Polynomial.C 24 * X + Polynomial.C 2048)
    ∀ (F : Fin (s + 2) → V) (U : Module.End ℂ V) (q : V →ₗ[ℂ] ℕ → ℂ),
      (∀ f n, q f n = PowerSeries.coeff n (qExpansion 1 ⇑f)) →
        Function.Injective q →
          (∀ i n, q (F i) n = if 2 ^ i.val ∣ n then a (n / 2 ^ i.val) else 0) →
            (∀ f n, q (U f) n = q f (2 * n)) →
              (∀ n, a (2 * n) = -24 * a n - 2048 * (if 2 ∣ n then a (n / 2) else 0)) →
                let W := span ℂ (Set.range F)
                let _dyadicOldFinite : FiniteDimensional ℂ W :=
                  FiniteDimensional.span_of_finite ℂ (Set.finite_range F)
                LinearIndependent ℂ F ∧
                  Module.finrank ℂ W = s + 2 ∧
                    U (F 0) = (-24 : ℂ) • F 0 - (2048 : ℂ) • F 1 ∧
                      (∀ (j : ℕ) (h : j + 1 < s + 2),
                          U (F ⟨j + 1, h⟩) = F ⟨j, by omega⟩) ∧
                        (∃ R : Module.End ℂ W,
                            (∀ x : W, (R x : V) = U x) ∧
                              R.charpoly = P ∧
                                minpoly ℂ R = P ∧
                                  (∀ i : Fin (s + 2),
                                      ((R ^ i.val)
                                            ⟨F ⟨s + 1, by omega⟩, subset_span ⟨_, rfl⟩⟩ :
                                          V) =
                                        F i.rev) ∧
                                    (s = 2 → ∃ x : W, R x ≠ 0 ∧ R (R x) = 0)) ∧
                          (∀ z : ℂ,
                            z ^ 2 + 24 * z + 2048 = 0 ↔
                              z = -12 + 4 * Complex.I * Real.sqrt 119 ∨
                                z = -12 - 4 * Complex.I * Real.sqrt 119) := by
  classical
  intro V a P F U q _ qinj qF qU relation W finite
  let _dyadicRestrictedFinite : FiniteDimensional ℂ W := finite
  have li := independent F q qF
  have size : Module.finrank ℂ W = s + 2 := by simpa [W] using (finrank_span_eq_card li)
  have f0 : U (F 0) = (-24 : ℂ) • F 0 - (2048 : ℂ) • F 1 := by
    apply qinj; funext n
    rw [qU, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, qF,
      qF, qF]
    simpa [Fin.val_one, smul_eq_mul] using relation n
  have step (i : ℕ) (h : i + 1 < s + 2) : U (F ⟨i + 1, h⟩) = F ⟨i, by omega⟩ := by
    apply qinj; funext n; rw [qU, qF, qF]; exact shift _ i n
  let R : Module.End ℂ W := U.restrict (stable F U f0 step)
  let G (i : Fin (s + 2)) : W := ⟨F i, subset_span ⟨i, rfl⟩⟩
  have liG : LinearIndependent ℂ G := LinearIndependent.of_comp W.subtype (by exact li)
  have f0G : R (G 0) = (-24 : ℂ) • G 0 - (2048 : ℂ) • G 1 := Subtype.ext f0
  have stepG (i : ℕ) (h : i + 1 < s + 2) : R (G ⟨i + 1, h⟩) = G ⟨i, by omega⟩ :=
    Subtype.ext (step i h)
  obtain ⟨ch, mi, pth, jord⟩ := block R G liG size f0G stepG
  refine
    ⟨li, size, f0, step,
      ⟨R, fun _ => rfl, ch, mi, fun i => congrArg Subtype.val (pth i), jord⟩, ?_⟩
  intro z
  have sq : (Real.sqrt 119 : ℂ) ^ 2 = 119 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 119)
  have fac :
    (z - (-12 + 4 * Complex.I * Real.sqrt 119)) *
        (z - (-12 - 4 * Complex.I * Real.sqrt 119)) =
      z ^ 2 + 24 * z + 2048 :=
    by linear_combination -16 * (Complex.I ^ 2) * sq - 1904 * Complex.I_sq
  rw [← fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]


end CuspForm
