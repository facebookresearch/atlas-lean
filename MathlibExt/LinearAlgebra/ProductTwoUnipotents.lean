/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition
import MathlibExt.LinearAlgebra.InvariantFactorsUniqueness
import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# Products of two unipotents with square-zero increments

A product `(1 + N) * (1 + M)` with `N² = M² = 0` is reversible. At the eigenvalue `-1`,
eliminating the second increment gives an anticommutator equation on each Jordan chain. An odd
chain cannot satisfy it, whereas on an even chain it is solved by raising alternate vectors.
Away from `-1`, the Cayley transform converts reversibility into similarity to the negative;
substitution of `-X` for `X` on the invariant factors then produces an involutory reverser.
-/

open Module LinearMap
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted
namespace UnipotentPair
private abbrev Fac {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : End K V) : Prop :=
  ∃ N M : End K V, N ^ 2 = 0 ∧ M ^ 2 = 0 ∧ (1 + N) * (1 + M) = A
private abbrev Rev {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : End K V) : Prop :=
  ∃ e : V ≃ₗ[K] V, ∀ x, A (e (A x)) = e x
private abbrev Jop {K : Type*} [Field K] (s : ℕ) (a : K) := (jordanBlock s a).mulVecLin
end UnipotentPair

namespace UnipotentPair

section Ring

variable {R : Type*} [Ring R]

private lemma one_add_mul_one_sub_of_sq_zero {N : R} (hN : N ^ 2 = 0) :
    (1 + N) * (1 - N) = 1 := by
  calc
    _ = 1 - N ^ 2 := by noncomm_ring
    _ = 1 := by rw [hN, sub_zero]

private lemma one_sub_mul_one_add_of_sq_zero {N : R} (hN : N ^ 2 = 0) :
    (1 - N) * (1 + N) = 1 := by
  calc
    _ = 1 - N ^ 2 := by noncomm_ring
    _ = 1 := by rw [hN, sub_zero]

/-- Clearing the first factor leaves precisely the square of the second increment. -/
private lemma residual_sq_identity (A N : R) (hN : N ^ 2 = 0) :
    (1 - N) * ((A - 1) ^ 2 - (A * N * A - N)) = ((1 - N) * A - 1) ^ 2 := by
  calc
    _ = ((1 - N) * A - 1) ^ 2 - N ^ 2 := by noncomm_ring
    _ = _ := by rw [hN, sub_zero]

private lemma equation_iff_residual_sq_zero (A N : R) (hN : N ^ 2 = 0) :
    A * N * A - N = (A - 1) ^ 2 ↔ ((1 - N) * A - 1) ^ 2 = 0 := by
  rw [← residual_sq_identity A N hN]
  constructor
  · intro h
    rw [h, sub_self, mul_zero]
  · intro h
    have h' := congrArg ((1 + N) * ·) h
    rw [← mul_assoc, one_add_mul_one_sub_of_sq_zero hN, one_mul, mul_zero] at h'
    exact (sub_eq_zero.mp h').symm

/-- The chart turns the anticommutator into twice the original quadratic expression. -/
private lemma minus_one_sandwich (S G N : R) (hc : Commute G S) (hG : G * (S - 1) = S + 1) :
    (S - 1) * (G * N + N * G) * (S - 1) = 2 * (S * N * S - N) := by
  have hG' : (S - 1) * G = S + 1 := (hc.sub_right (Commute.one_right G)).eq.symm.trans hG
  calc
    _ = ((S - 1) * G) * N * (S - 1) + (S - 1) * N * (G * (S - 1)) := by
      rw [mul_add, add_mul]; simp only [mul_assoc]
    _ = _ := by rw [hG', hG, two_mul]; noncomm_ring

end Ring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A factorization into two square-zero increments is equivalent to a one-witness equation. -/
private theorem fac_iff_exists_sq_zero (A : End K V) :
    Fac A ↔ ∃ N : End K V, N ^ 2 = 0 ∧ A * N * A - N = (A - 1) ^ 2 := by
  constructor
  · rintro ⟨N, M, hN, hM, rfl⟩
    refine ⟨N, hN, (equation_iff_residual_sq_zero _ _ hN).mpr ?_⟩
    rwa [← mul_assoc, one_sub_mul_one_add_of_sq_zero hN, one_mul, add_sub_cancel_left]
  · rintro ⟨N, hN, hA⟩
    refine ⟨N, (1 - N) * A - 1, hN, (equation_iff_residual_sq_zero A N hN).mp hA, ?_⟩
    rw [add_comm 1 (_ - 1), sub_add_cancel, ← mul_assoc, one_add_mul_one_sub_of_sq_zero hN,
      one_mul]

/-- On the minus-one chart, the quadratic equation is linear in the witness `N`. -/
private theorem minus_one_chart_iff [NeZero (2 : K)] (S G : End K V) (hu : IsUnit (S - 1))
    (hc : Commute G S) (hG : G * (S - 1) = S + 1) (N : End K V) :
    S * N * S - N = (S - 1) ^ 2 ↔ G * N + N * G = 2 := by
  have h2 : IsUnit (2 : End K V) := by
    have h := (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map (algebraMap K (End K V))
    rwa [← one_add_one_eq_two (R := K), map_add, map_one, one_add_one_eq_two] at h
  have hR : (S - 1) * 2 * (S - 1) = 2 * (S - 1) ^ 2 := by noncomm_ring
  calc
    _ ↔ 2 * (S * N * S - N) = 2 * (S - 1) ^ 2 := h2.mul_right_inj.symm
    _ ↔ (S - 1) * (G * N + N * G) * (S - 1) = (S - 1) * 2 * (S - 1) := by
      rw [minus_one_sandwich S G N hc hG, hR]
    _ ↔ _ := hu.mul_left_inj.trans hu.mul_right_inj

end UnipotentPair

open Polynomial MathlibExt.LinearAlgebra.InvariantFactors

noncomputable section

namespace LinearMap

variable {K : Type*} [Field K]

private abbrev negVar : K[X] ≃ₐ[K] K[X] := algEquivAevalNegX

private theorem negVar_twice (p : K[X]) : negVar (negVar p) = p :=
  comp_neg_X_comp_neg_X p

private theorem negVar_X : negVar (X : K[X]) = -X := by simp [negVar]

private abbrev modulusIdeal (p : K[X]) : Ideal K[X] := Ideal.span {p}

private theorem map_modulusIdeal (p : K[X]) :
    (modulusIdeal p).map negVar.toRingHom = modulusIdeal (negVar p) := by
  simp [modulusIdeal, Ideal.map_span]

private abbrev Coordinates (r : ℕ) {k : ℕ} (a : Fin k → K[X]) :=
  (Fin r → K[X]) × (∀ i, K[X] ⧸ modulusIdeal (a i))

private noncomputable def cyclicSubst {p q : K[X]}
    (h : modulusIdeal q = (modulusIdeal p).map negVar.toRingHom) :
    (K[X] ⧸ modulusIdeal p) ≃ₐ[K] K[X] ⧸ modulusIdeal q :=
  Ideal.quotientEquivAlg _ _ negVar h

private theorem cyclicSubst_mk {p q : K[X]} (h) (u : K[X]) :
    cyclicSubst (p := p) (q := q) h (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ (negVar u) := rfl

private theorem cyclicSubst_smul {p q : K[X]} (h) (f : K[X]) (z : K[X] ⧸ modulusIdeal p) :
    cyclicSubst (p := p) (q := q) h (f • z) = negVar f • cyclicSubst h z := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
  change cyclicSubst h (Ideal.Quotient.mk _ (f * u)) = _
  rw [cyclicSubst_mk, cyclicSubst_mk, map_mul]
  rfl

private noncomputable def substCoords (r : ℕ) {k : ℕ} {a b : Fin k → K[X]}
    (h : ∀ i, modulusIdeal (b i) = (modulusIdeal (a i)).map negVar.toRingHom) :
    Coordinates r a ≃ₗ[K] Coordinates r b :=
  (LinearEquiv.piCongrRight fun _ : Fin r => negVar.toLinearEquiv).prodCongr
    (LinearEquiv.piCongrRight fun i => (cyclicSubst (h i)).toLinearEquiv)

private theorem substCoords_smul (r : ℕ) {k : ℕ} {a b : Fin k → K[X]} (h) (f : K[X])
    (z : Coordinates r a) :
    substCoords r (a := a) (b := b) h (f • z) = negVar f • substCoords r h z := by
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · exact map_mul negVar f (z.1 j)
  · exact cyclicSubst_smul (h i) f (z.2 i)

private theorem substCoords_twice (r : ℕ) {k : ℕ} {a : Fin k → K[X]} (h) (z : Coordinates r a) :
    substCoords r (a := a) (b := a) h (substCoords r h z) = z := by
  refine Prod.ext (funext fun j => negVar_twice (z.1 j)) (funext fun i => ?_)
  change cyclicSubst (h i) (cyclicSubst (h i) (z.2 i)) = z.2 i
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (z.2 i)
  rw [← hu, cyclicSubst_mk, cyclicSubst_mk, negVar_twice]

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In finite dimension, similarity to the negative is witnessed by a sign-reversing
involution. No splitting or characteristic assumption is needed. -/
private theorem exists_involution_of_similar_neg (H : Module.End K V)
    (hs : ∃ e : V ≃ₗ[K] V, ∀ x, e (H x) = -(H (e x))) :
    ∃ J : Module.End K V, J ^ 2 = 1 ∧ J * H = -(H * J) := by
  classical
  obtain ⟨e, he⟩ := hs
  obtain ⟨r, k, a, ha₀, ha₁, ha, ⟨d⟩⟩ :=
    exists_invariantFactorDecomposition (R := K[X]) (Module.AEval' H)
  let c : V ≃ₗ[K] Coordinates r a := (Module.AEval'.of H).trans (d.restrictScalars K)
  have hc (x : V) : c (H x) = (X : K[X]) • c x := by
    change d (Module.AEval'.of H (H x)) = X • d (Module.AEval'.of H x)
    rw [← Module.AEval'.X_smul_of, map_smul]
  let b (i : Fin k) := negVar (a i)
  have hb (i : Fin k) : modulusIdeal (b i) = (modulusIdeal (a i)).map negVar.toRingHom :=
    (map_modulusIdeal _).symm
  let t := substCoords r hb
  -- The similarity and substitution each reverse X, so their composite preserves X.
  let d' : Module.AEval' H ≃ₗ[K[X]] Coordinates r b :=
    LinearEquiv.ofAEval H ((e.trans c).trans t) (fun x => by
      change t (c (e (H x))) = X • t (c (e x))
      rw [he, map_neg, hc, map_neg, substCoords_smul, negVar_X]
      exact (congrArg Neg.neg (neg_smul (X : K[X]) (t (c (e x))))).trans (neg_neg _))
  have h₀ (i : Fin k) : b i ≠ 0 :=
    (map_ne_zero_iff (negVar (K := K)) negVar.injective (x := a i)).2 (ha₀ i)
  have h₁ (i : Fin k) : ¬ IsUnit (b i) := fun hu =>
    ha₁ i ((MulEquiv.isUnit_map (negVar (K := K)) (x := a i)).mp hu)
  have hdiv (i j : Fin k) (hij : i ≤ j) : b i ∣ b j :=
    map_dvd (a := a i) (b := a j) (negVar (K := K)) (ha i j hij)
  obtain ⟨_, hlen, hassoc⟩ := invariantFactors_unique a b ha₀ h₀ ha₁ h₁ ha hdiv d d'
  have hfix (i : Fin k) : modulusIdeal (a i) = (modulusIdeal (a i)).map negVar.toRingHom := by
    rw [map_modulusIdeal]
    exact Ideal.span_singleton_eq_span_singleton.mpr (hassoc i)
  let s := substCoords r hfix
  let J := (c.trans (s.trans c.symm)).toLinearMap
  have hJ (x : V) : c (J x) = s (c x) := c.apply_symm_apply _
  refine ⟨J, ?_, ?_⟩
  · rw [pow_two]
    apply LinearMap.ext
    intro x
    apply c.injective
    change c (J (J x)) = c x
    rw [hJ, hJ]
    exact substCoords_twice r hfix (c x)
  · apply LinearMap.ext
    intro x
    apply c.injective
    change c (J (H x)) = c (-(H (J x)))
    rw [hJ, map_neg, hc, hc, hJ, substCoords_smul, negVar_X]
    exact neg_smul (X : K[X]) (s (c x))

end LinearMap

end

namespace UnipotentPair

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Alternating signs on each Jordan chain anticommute with the lowering map. -/
private theorem exists_sign_of_isNilpotent (H : End K V) (hH : IsNilpotent H) :
    ∃ e : V ≃ₗ[K] V, H * e.toLinearMap + e.toLinearMap * H = 0 := by
  classical
  obtain ⟨k, d, b, hz, hs, _⟩ := Module.End.exists_jordanBasis_of_isNilpotent H hH
  let w : (Σ i, Fin (d i + 1)) → K := fun p ↦ (-1) ^ p.2.val
  have hw (p) : IsUnit (w p) := isUnit_iff_ne_zero.mpr (neg_one_pow_ne_zero _)
  let e := b.equiv (b.isUnitSMul hw) (Equiv.refl _)
  have he (p) : e (b p) = w p • b p := by simp [e, Basis.isUnitSMul_apply]
  refine ⟨e, b.ext ?_⟩
  rintro ⟨i, j⟩
  change H (e (b ⟨i, j⟩)) + e (H (b ⟨i, j⟩)) = 0
  refine Fin.cases ?_ (fun q ↦ ?_) j
  · rw [he, map_smul, hz, map_zero, smul_zero, add_zero]
  · rw [he, map_smul, hs, he]
    simp [w, pow_succ]

/-- A unipotent operator is reversed by a linear equivalence in characteristic other than two. -/
private theorem rev_of_isNilpotent_sub_one (A : End K V) (h₂ : (2 : K) ≠ 0)
    (hA : IsNilpotent (A - 1)) : Rev A := by
  classical
  -- A + 1 = 2 + (A - 1), a commuting sum of a unit and a nilpotent.
  have htwo : IsUnit (2 : End K V) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using
      (isUnit_iff_ne_zero.mpr h₂).map (algebraMap K (End K V))
  have hu : IsUnit (A + 1) := by
    rw [show A + 1 = 2 + (A - 1) by rw [← one_add_one_eq_two]; abel]
    exact hA.isUnit_add_left_of_commute htwo (by simp [Commute, SemiconjBy, mul_two, two_mul])
  obtain ⟨u, hu⟩ := hu
  have hc : Commute (A - 1) (u : End K V) := by
    rw [hu]
    change (A - 1) * (A + 1) = (A + 1) * (A - 1)
    noncomm_ring
  -- The Cayley transform and both denominator-clearing identities.
  let H := (A - 1) * (↑u⁻¹ : End K V)
  have hH : IsNilpotent H := hc.units_inv_right.isNilpotent_mul_right hA
  have hR : H * (A + 1) = A - 1 := by
    rw [← hu]; simp [H, mul_assoc]
  have hL : (A + 1) * H = A - 1 := by
    rw [← hu, show H = (↑u⁻¹ : End K V) * (A - 1) from hc.units_inv_right.eq, ← mul_assoc]
    simp
  obtain ⟨e, he⟩ := exists_sign_of_isNilpotent H hH
  let E := e.toLinearMap
  change H * E + E * H = 0 at he
  have hcleared : (A - 1) * E * (A + 1) + (A + 1) * E * (A - 1) = 0 := calc
    _ = (A + 1) * (H * E + E * H) * (A + 1) := by
      conv_rhs =>
        rw [mul_add (A + 1) (H * E) (E * H), add_mul _ _ (A + 1), ← mul_assoc (A + 1) H E, hL,
          mul_assoc (A + 1) (E * H), mul_assoc E H, hR, ← mul_assoc (A + 1) E]
    _ = 0 := by rw [he, mul_zero, zero_mul]
  have htwice : (2 : K) • (A * E * A - E) = 0 := calc
    _ = (A - 1) * E * (A + 1) + (A + 1) * E * (A - 1) := by
      rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
      noncomm_ring
    _ = 0 := hcleared
  have hrev : A * E * A = E := sub_eq_zero.mp ((smul_eq_zero.mp htwice).resolve_left h₂)
  exact ⟨e, DFunLike.congr_fun hrev⟩

end UnipotentPair

namespace UnipotentPair

private theorem factor_identities {R : Type*} [Ring R] (N M : R)
    (hN : N ^ 2 = 0) (hM : M ^ 2 = 0) :
    let A := (1 + N) * (1 + M)
    let B := (1 - M) * (1 - N)
    let D := N - M
    A * B = 1 ∧ B * A = 1 ∧ D * A = B * D ∧ D * B = A * D ∧
      D ^ 2 = -((A - 1) ^ 2) * B ∧ (A - 1) ^ 2 = (-A) * D ^ 2 := by
  dsimp only
  have hNN : N * N = 0 := by simpa only [pow_two] using hN
  have hMM : M * M = 0 := by simpa only [pow_two] using hM
  have hNN' (x : R) : N * (N * x) = 0 := by rw [← mul_assoc, hNN, zero_mul]
  have hMM' (x : R) : M * (M * x) = 0 := by rw [← mul_assoc, hMM, zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> noncomm_ring [hNN, hMM, hNN', hMM']

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem rev_of_isCompl (A : End K V) {P Q : Submodule K V} (hc : IsCompl P Q)
    (hP : ∀ x ∈ P, A x ∈ P) (hQ : ∀ x ∈ Q, A x ∈ Q)
    (hrP : Rev (A.restrict hP)) (hrQ : Rev (A.restrict hQ)) : Rev A := by
  obtain ⟨eP, heP⟩ := hrP
  obtain ⟨eQ, heQ⟩ := hrQ
  let s := P.prodEquivOfIsCompl Q hc
  let e := (s.symm.trans (eP.prodCongr eQ)).trans s
  have hs (p : P) (q : Q) : A (s (p, q)) = s (A.restrict hP p, A.restrict hQ q) :=
    map_add A (p : V) (q : V)
  have he (p : P) (q : Q) : e (s (p, q)) = s (eP p, eQ q) := by simp [e]
  refine ⟨e, fun x ↦ ?_⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := s.surjective x
  rw [hs, he, hs, he, heP, heQ]

private theorem range_invariant {F S : End K V} (h : Commute F S) :
    ∀ x ∈ range S, F x ∈ range S := by
  rintro _ ⟨y, rfl⟩
  exact ⟨F y, DFunLike.congr_fun h.eq.symm y⟩

/-- Products of two index-two unipotents are reversible, by splitting off a
unipotent summand from the invertible part of the intertwiner `N - M`. -/
private theorem rev_of_fac [FiniteDimensional K V] [NeZero (2 : K)]
    (A : End K V) (hA : Fac A) : Rev A := by
  obtain ⟨N, M, hN, hM, hfac⟩ := hA
  let B := (1 - M) * (1 - N)
  let D := N - M
  obtain ⟨hAB, _, hDA, hDB, _, hsq⟩ := factor_identities N M hN hM
  rw [hfac] at hAB hDA hDB hsq
  change A * B = 1 at hAB
  change D * A = B * D at hDA
  change D * B = A * D at hDB
  let T := D ^ 2
  change (A - 1) ^ 2 = (-A) * T at hsq
  have hAT : Commute A T := by
    change A * D ^ 2 = D ^ 2 * A
    rw [pow_two, ← mul_assoc, ← hDB, mul_assoc, ← hDA, ← mul_assoc]
  -- Choose a positive Fitting exponent for D², which commutes with A as well as D.
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow T)
  let S := T ^ (k + 1)
  let P := ker S
  let Q := range S
  have hc : IsCompl P Q := hk (k + 1) (Nat.le_succ k)
  have hAS : Commute A S := hAT.pow_right _
  have hP (x : V) (hx : x ∈ P) : A x ∈ P := by
    change S (A x) = 0
    rw [← show A (S x) = S (A x) from DFunLike.congr_fun hAS.eq x,
      show S x = 0 from hx, map_zero]
  have hQ : ∀ x ∈ Q, A x ∈ Q := range_invariant hAS
  apply rev_of_isCompl A hc hP hQ
  · apply rev_of_isNilpotent_sub_one _ (NeZero.ne (2 : K))
    have hd (x : V) (hx : x ∈ P) : (A - 1) x ∈ P := P.sub_mem (hP x hx) hx
    have hdiff : A.restrict hP - 1 = (A - 1).restrict hd := by ext; rfl
    have hpow : (A - 1) ^ (2 * (k + 1)) = (-A) ^ (k + 1) * S := by
      rw [pow_mul, hsq, hAT.neg_left.mul_pow]
    refine ⟨2 * (k + 1), ?_⟩
    rw [hdiff, Module.End.pow_restrict]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((A - 1) ^ (2 * (k + 1))) (x : V) = 0
    rw [hpow, mul_apply_eq_comp, show S (x : V) = 0 from x.property, map_zero]
  · have hDS : Commute D S := ((Commute.refl D).pow_right 2).pow_right _
    have hD : ∀ x ∈ Q, D x ∈ Q := range_invariant hDS
    have hinj : Function.Injective (D.restrict hD) := by
      apply (injective_iff_map_eq_zero _).2
      intro x hx
      have hxD : D (x : V) = 0 := congrArg Subtype.val hx
      have hxP : (x : V) ∈ P := by
        change (T ^ (k + 1)) (x : V) = 0
        simp only [pow_succ, mul_apply_eq_comp, T, hxD, map_zero]
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hc.disjoint (x : V) hxP x.property
    refine ⟨LinearEquiv.ofInjectiveEndo (D.restrict hD) hinj, fun x ↦ ?_⟩
    apply Subtype.ext
    change A (D (A (x : V))) = D (x : V)
    have hADA : A * (D * A) = D := by rw [hDA, ← mul_assoc, hAB, one_mul]
    exact DFunLike.congr_fun hADA (x : V)

end UnipotentPair

namespace UnipotentPair

section Ring

variable {R : Type*} [Ring R] {A E H J N : R}

private noncomputable def cayley (A : R) (hu : IsUnit (A + 1)) : R :=
  (A - 1) * ↑hu.unit⁻¹

private lemma cayley_mul (hu : IsUnit (A + 1)) : cayley A hu * (A + 1) = A - 1 := by
  rw [cayley, mul_assoc, hu.val_inv_mul, mul_one]

private lemma mul_cayley (hu : IsUnit (A + 1)) : (A + 1) * cayley A hu = A - 1 := by
  apply hu.mul_right_cancel
  rw [mul_assoc, cayley_mul]
  noncomm_ring

/-- Clearing the Cayley denominator on both sides turns anticommutation into reversal. -/
private lemma cayley_anticommutes (hu : IsUnit (A + 1)) (hE : A * (E * A) = E) :
    E * cayley A hu = -(cayley A hu * E) := by
  apply hu.mul_right_cancel
  apply hu.mul_left_cancel
  calc
    (A + 1) * (E * cayley A hu * (A + 1)) = (A + 1) * E * (A - 1) := by
      simp only [mul_assoc, cayley_mul]
    _ = -((A - 1) * E * (A + 1)) := by noncomm_ring [hE]
    _ = (A + 1) * (-(cayley A hu * E) * (A + 1)) := by
      simp only [neg_mul, mul_neg, ← mul_assoc, mul_cayley]

/-- An anticommuting involution gives a square-zero solution to the chart equation. -/
private lemma chart_nilpotent (hJ : J ^ 2 = 1) (hJH : J * H = -(H * J)) :
    (H * (1 + J)) ^ 2 = 0 ∧
      H * (H * (1 + J)) + H * (1 + J) * H = 2 * H ^ 2 := by
  have hflip : (1 + J) * H = H * (1 - J) := by noncomm_ring [hJH]
  have hJJ : J * J = 1 := by simpa only [pow_two] using hJ
  have hprod : (1 - J) * (1 + J) = 0 := by noncomm_ring [hJJ]
  constructor
  · calc
      (H * (1 + J)) ^ 2 = H * ((1 + J) * H) * (1 + J) := by simp only [pow_two, mul_assoc]
      _ = H * H * ((1 - J) * (1 + J)) := by rw [hflip]; simp only [mul_assoc]
      _ = 0 := by rw [hprod, mul_zero]
  · rw [mul_assoc H (1 + J) H, hflip]
    noncomm_ring

/-- Transport the chart equation back to `A`, retaining the factor of two. -/
private lemma clear_chart (hL : (A + 1) * H = A - 1) (hR : H * (A + 1) = A - 1)
    (hs : H * N + N * H = 2 * H ^ 2) :
    2 * (A * N * A - N) = 2 * (A - 1) ^ 2 := by
  calc
    2 * (A * N * A - N) = (A - 1) * N * (A + 1) + (A + 1) * N * (A - 1) := by
      noncomm_ring
    _ = ((A + 1) * H) * N * (A + 1) + (A + 1) * N * (H * (A + 1)) := by rw [hL, hR]
    _ = (A + 1) * (H * N + N * H) * (A + 1) := by noncomm_ring
    _ = 2 * (((A + 1) * H) * (H * (A + 1))) := by rw [hs]; noncomm_ring
    _ = 2 * (A - 1) ^ 2 := by rw [hL, hR, pow_two]

end Ring

/-- On the chart where `A + 1` is a unit, reversibility suffices for factorization. -/
private theorem regularChart_sufficiency {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : End K V)
    (hu : IsUnit (A + 1)) (hrev : Rev A) : Fac A := by
  let H := cayley A hu
  obtain ⟨e, he⟩ := hrev
  have hE : A * (e.toLinearMap * A) = e.toLinearMap := LinearMap.ext he
  have hanti : e.toLinearMap * H = -(H * e.toLinearMap) := cayley_anticommutes hu hE
  obtain ⟨J, hJ, hJH⟩ := LinearMap.exists_involution_of_similar_neg H
    ⟨e, fun x => LinearMap.congr_fun hanti x⟩
  let N := H * (1 + J)
  obtain ⟨hN, hs⟩ := chart_nilpotent hJ hJH
  refine (fac_iff_exists_sq_zero A).mpr ⟨N, hN, ?_⟩
  have hd := clear_chart (N := N) (mul_cayley hu) (cayley_mul hu) hs
  apply smul_right_injective (End K V) (NeZero.ne (2 : K))
  simpa only [two_smul, two_mul] using hd

end UnipotentPair

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/-- On a single lowering chain, an anticommutator equal to twice the identity forces
an even chain length. No nilpotence hypothesis on `N` is needed. -/
private theorem even_of_chain_anticommutator_eq_two (G N : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (hz : G (b 0) = 0)
    (hs : ∀ j : Fin d, G (b j.succ) = b j.castSucc) (h₂ : (2 : K) ≠ 0)
    (h : G * N + N * G = 2) : Even (d + 1) := by
  classical
  have lower (i : Fin (d + 1)) : (G ^ i.val) (b i) = b 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih => simpa [pow_succ, mul_apply_eq_comp, hs] using ih
  have nil : G ^ (d + 1) = 0 := by
    apply b.ext
    intro i
    have hi : d + 1 = (d - i.val) + 1 + i.val := by omega
    have hp := congrArg (fun n : ℕ => G ^ n) hi
    rw [hp, pow_add, mul_apply_eq_comp, lower, pow_succ, mul_apply_eq_comp, hz, map_zero,
      LinearMap.zero_apply]
  have comm : Commute (G ^ 2) N := by
    have h' : N * G = 2 - G * N := eq_sub_of_add_eq' h
    change G ^ 2 * N = N * G ^ 2
    calc G ^ 2 * N = G * (2 - N * G) := by rw [← eq_sub_of_add_eq h, pow_two, mul_assoc]
         _ = (2 - G * N) * G := by noncomm_ring
         _ = N * G ^ 2 := by rw [← h', pow_two, mul_assoc]
  by_contra hodd
  have hd : d = 2 * (d / 2) := by rw [Nat.even_iff] at hodd; omega
  have cd : Commute (G ^ d) N := by
    conv_lhs => rw [hd, pow_mul]
    exact comm.pow_left _
  have eqv := DFunLike.congr_fun cd.eq (b (Fin.last d))
  have ht : (G ^ d) (b (Fin.last d)) = b 0 := lower (Fin.last d)
  change (G ^ d) (N (b (Fin.last d))) = N ((G ^ d) (b (Fin.last d))) at eqv
  rw [ht] at eqv
  have hn : G (N (b 0)) = 0 := by
    rw [← eqv, ← mul_apply_eq_comp, ← pow_succ', nil, LinearMap.zero_apply]
  have hb := DFunLike.congr_fun h (b 0)
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hn, hz, map_zero,
    add_zero] at hb
  have hscalar : (2 : K) • b 0 = 0 := by
    simpa [two_smul, show (2 : Module.End K V) = 1 + 1 by norm_num] using hb.symm
  exact (smul_ne_zero h₂ (b.ne_zero 0)) hscalar

/-- An even lowering chain admits a square-zero partner, obtained by raising the even
basis indices with coefficient two and killing the odd ones. -/
private theorem exists_sq_zero_chain_anticommutator_eq_two (G : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (hz : G (b 0) = 0)
    (hs : ∀ j : Fin d, G (b j.succ) = b j.castSucc) (he : Even (d + 1)) :
    ∃ N : Module.End K V, N ^ 2 = 0 ∧ G * N + N * G = 2 := by
  classical
  rw [Nat.even_iff] at he
  let N : Module.End K V := b.constr K fun i =>
    if h : i.val % 2 = 0 then (2 : K) • b ⟨i.val + 1, by omega⟩ else 0
  have odd (i : Fin (d + 1)) (hi : i.val % 2 ≠ 0) : N (b i) = 0 := by
    simp only [N, Module.Basis.constr_basis, hi, ↓reduceDIte]
  have up (j : Fin d) (hj : j.val % 2 = 0) : N (b j.castSucc) = (2 : K) • b j.succ := by
    simp only [N, Module.Basis.constr_basis, Fin.val_castSucc, hj, ↓reduceDIte, Fin.succ]
  have pair (i : Fin (d + 1)) (hi : i.val % 2 = 0) :
      N (N (b i)) = 0 ∧ G (N (b i)) = (2 : K) • b i := by
    let j : Fin d := ⟨i.val, by omega⟩
    have hij : i = j.castSucc := Fin.ext rfl
    have hj : j.succ.val % 2 ≠ 0 := by change (i.val + 1) % 2 ≠ 0; omega
    rw [hij, up j hi, map_smul, map_smul, odd _ hj, smul_zero, hs]
    exact ⟨rfl, rfl⟩
  refine ⟨N, b.ext (fun i => ?_), b.ext (fun i => ?_)⟩
  · change (N ^ 2) (b i) = 0
    rw [pow_two, mul_apply_eq_comp]
    by_cases hi : i.val % 2 = 0
    · exact (pair i hi).1
    · rw [odd _ hi, map_zero]
  · suffices G (N (b i)) + N (G (b i)) = (2 : K) • b i by
      simpa [mul_apply_eq_comp, two_smul, show (2 : Module.End K V) = 1 + 1 by norm_num] using this
    cases i using Fin.cases with
    | zero => rw [(pair 0 (by simp)).2, hz, map_zero N, add_zero]
    | succ j =>
      rw [hs]
      by_cases hj : j.val % 2 = 0
      · have ho : j.succ.val % 2 ≠ 0 := by change (j.val + 1) % 2 ≠ 0; omega
        rw [odd _ ho, map_zero, zero_add, up _ hj]
      · have he' : j.succ.val % 2 = 0 := by change (j.val + 1) % 2 = 0; omega
        rw [(pair _ he').2, odd _ hj, add_zero]

end LinearMap

open Module LinearMap
open scoped Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace UnipotentPair

variable {K : Type*} [Field K]

private abbrev negBlock (K : Type*) [Field K] (s : ℕ) := jordanBlock s (-1 : K)
private abbrev minusMat (K : Type*) [Field K] (s : ℕ) := negBlock K s - 1

private theorem minusMat_upper (s : ℕ) : (minusMat K s).IsUpperTriangular := by
  apply Matrix.BlockTriangular.sub _ Matrix.blockTriangular_one
  intro i j h
  change j < i at h
  have h' : i.val + 1 ≠ j.val := by omega
  simp [negBlock, jordanBlock_apply, h', h.ne']

private theorem minusMat_diag (s : ℕ) (i : Fin s) : minusMat K s i i = -2 := by
  simp [minusMat, negBlock, jordanBlock_apply, Matrix.sub_apply]
  ring

private theorem triangular_pow_diag {s : ℕ} {T : Matrix (Fin s) (Fin s) K}
    (hT : T.IsUpperTriangular) (n : ℕ) (i : Fin s) : (T ^ n) i i = T i i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · rw [(hT.pow n) h, zero_mul]
      · rw [hT h, mul_zero]
    · simp

private theorem unit_of_upper {s : ℕ} (T : Matrix (Fin s) (Fin s) K)
    (ht : T.IsUpperTriangular) (hd : ∀ i, T i i ≠ 0) : IsUnit T := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, T.det_of_isUpperTriangular ht]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

private theorem shift_entry {s : ℕ} (i j : Fin s) :
    (negBlock K s + 1) i j = if i.val + 1 = j.val then 1 else 0 := by
  by_cases h : i = j
  · subst j; simp [negBlock, jordanBlock_apply, Matrix.add_apply]
  · simp [negBlock, jordanBlock_apply, Matrix.add_apply, h]

private theorem shift_col {s : ℕ} (j : Fin s) (i : Fin s) :
    (((negBlock K s).mulVecLin + 1) (Pi.single j 1)) i =
      if i.val + 1 = j.val then 1 else 0 := by
  have h : Matrix.toLinAlgEquiv' (negBlock K s + 1) = (negBlock K s).mulVecLin + 1 := by
    rw [map_add, map_one]; rfl
  rw [← h, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
  exact shift_entry i j

variable [NeZero (2 : K)]

/-- Subtracting the identity from a negative Jordan block gives a unit, including in size zero. -/
private theorem isUnit_negJordan_sub_one (s : ℕ) :
    IsUnit ((jordanBlock s (-1 : K)).mulVecLin - 1) := by
  have hu := unit_of_upper (minusMat K s) (minusMat_upper s) (fun i => by
    rw [minusMat_diag]; exact neg_ne_zero.mpr (NeZero.ne (2 : K)))
  change IsUnit (Matrix.toLinAlgEquiv' (negBlock K s) - 1)
  simpa only [minusMat, map_sub, map_one] using hu.map Matrix.toLinAlgEquiv'

private def columnPowers (K : Type*) [Field K] (s : ℕ) : Matrix (Fin s) (Fin s) K :=
  fun i j => (minusMat K s ^ j.val) i j

private theorem columnPowers_unit (s : ℕ) : IsUnit (columnPowers K s) := by
  apply unit_of_upper
  · intro i j h
    exact ((minusMat_upper s).pow j.val) h
  · intro i
    change (minusMat K s ^ i.val) i i ≠ 0
    rw [triangular_pow_diag (minusMat_upper s), minusMat_diag]
    exact pow_ne_zero _ (neg_ne_zero.mpr (NeZero.ne (2 : K)))

/-- Column `j` is `(A - 1)^j` applied to the standard vector `e_j`. -/
private noncomputable def minusChainBasis (K : Type*) [Field K] [NeZero (2 : K)] (s : ℕ) :
    Basis (Fin s) K (Fin s → K) :=
  (Pi.basisFun K (Fin s)).map ((columnPowers K s).toLinearEquiv' (columnPowers_unit s).invertible)

private theorem minusChainBasis_apply (s : ℕ) (j : Fin s) :
    minusChainBasis K s j = (((jordanBlock s (-1 : K)).mulVecLin - 1) ^ j.val)
      (Pi.single j 1) := by
  have h : Matrix.toLinAlgEquiv' (minusMat K s) = (negBlock K s).mulVecLin - 1 := by
    rw [minusMat, map_sub, map_one]; rfl
  rw [← h, ← map_pow, minusChainBasis, Basis.map_apply, Pi.basisFun_apply]
  change (columnPowers K s) *ᵥ (Pi.single j 1) = (minusMat K s ^ j.val) *ᵥ (Pi.single j 1)
  simp only [Matrix.mulVec_single_one]
  rfl

/-- The negative Cayley chart, `(A - 1)⁻¹ * (A + 1)` with the inverse taken in units. -/
private noncomputable def minusChainGenerator (K : Type*) [Field K] [NeZero (2 : K)] (s : ℕ) :
    End K (Fin s → K) :=
  ↑(isUnit_negJordan_sub_one (K := K) s).unit⁻¹ * ((jordanBlock s (-1 : K)).mulVecLin + 1)

/-- The explicit basis is one chain for the explicit chart generator. -/
private theorem minusChainGenerator_spec (d : ℕ) :
    let A := (jordanBlock (d + 1) (-1 : K)).mulVecLin
    let G := minusChainGenerator K (d + 1)
    let b := minusChainBasis K (d + 1)
    Commute G A ∧ G * (A - 1) = A + 1 ∧ G (b 0) = 0 ∧
      ∀ j : Fin d, G (b j.succ) = b j.castSucc := by
  classical
  let s := d + 1
  let A := (negBlock K s).mulVecLin
  let U := A - 1
  let J := A + 1
  let hu := isUnit_negJordan_sub_one (K := K) s
  let u := hu.unit
  have he : (u : End K (Fin s → K)) = U := hu.unit_spec
  have ha : Commute A U := (Commute.refl A).sub_right (Commute.one_right A)
  have hJ : Commute J U := ha.add_left (Commute.one_left U)
  have hau : Commute A ↑u := he ▸ ha
  let G := minusChainGenerator K s
  have hG : G = ↑u⁻¹ * J := rfl
  have hGU : G * U = J := by
    rw [hG, mul_assoc, hJ.eq, ← mul_assoc, ← he, Units.inv_mul, one_mul]
  change Commute G A ∧ G * U = J ∧ G (minusChainBasis K s 0) = 0 ∧
    ∀ j : Fin d, G (minusChainBasis K s j.succ) = minusChainBasis K s j.castSucc
  refine ⟨?_, hGU, ?_, ?_⟩
  · exact hau.units_inv_right.symm.mul_left ((Commute.refl A).add_left (Commute.one_left A))
  · rw [minusChainBasis_apply]
    change G ((U ^ 0) (Pi.single (0 : Fin (d + 1)) 1)) = 0
    have hz : J (Pi.single (0 : Fin (d + 1)) 1) = 0 := by
      ext i
      simpa [J, A, s] using (shift_col (K := K) (0 : Fin (d + 1)) i)
    simp [hG, hz]
  · intro j
    rw [minusChainBasis_apply, minusChainBasis_apply]
    have hs : J (Pi.single j.succ 1) = Pi.single j.castSucc 1 := by
      ext i
      rw [show (J (Pi.single j.succ 1)) i = _ from shift_col (K := K) j.succ i]
      simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    have hstep : G * U ^ (j.val + 1) = U ^ j.val * J := by
      rw [pow_succ', ← mul_assoc, hGU, (hJ.pow_right _).eq]
    change (G * U ^ (j.val + 1)) (Pi.single j.succ 1) = (U ^ j.val) (Pi.single j.castSucc 1)
    rw [hstep, mul_apply_eq_comp, hs]

/-- The negative Jordan-block chart, with its denominator unit and single chain basis. -/
private theorem negJordan_minus_chain (d : ℕ) :
    let A := (jordanBlock (d + 1) (-1 : K)).mulVecLin
    IsUnit (A - 1) ∧ ∃ (G : End K (Fin (d + 1) → K))
      (b : Basis (Fin (d + 1)) K (Fin (d + 1) → K)),
      Commute G A ∧ G * (A - 1) = A + 1 ∧ G (b 0) = 0 ∧
        ∀ j : Fin d, G (b j.succ) = b j.castSucc :=
  ⟨isUnit_negJordan_sub_one _, minusChainGenerator K _, minusChainBasis K _,
    minusChainGenerator_spec d⟩

end UnipotentPair

namespace UnipotentPair

variable {K : Type*} [Field K]

private theorem jop_coord (s : ℕ) (a : K) (x : Fin s → K) (i : Fin s) :
    Jop s a x i = a * x i + (if h : i.val + 1 < s then x ⟨i.val + 1, h⟩ else 0) := by
  classical
  change ∑ j : Fin s, jordanBlock s a i j * x j = _
  have hrow (j : Fin s) : jordanBlock s a i j * x j =
      (if j = i then a * x i else 0) + (if i.val + 1 = j.val then x j else 0) := by
    by_cases he : j = i
    · subst j
      simp [jordanBlock]
    · simp [jordanBlock, he, Ne.symm he, ite_mul]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  split_ifs with h
  · let l : Fin s := ⟨i.val + 1, h⟩
    have hl (j : Fin s) : i.val + 1 = j.val ↔ l = j := by
      change l.val = j.val ↔ l = j
      exact Fin.ext_iff.symm
    simp_rw [hl]
    simp [l]
  · have hl (j : Fin s) : i.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [hl]

private theorem jop_add_one_coord (s : ℕ) (a : K) (x : Fin s → K) (i : Fin s) :
    (Jop s a + 1) x i = (a + 1) * x i + (if h : i.val + 1 < s then x ⟨i.val + 1, h⟩ else 0) := by
  change Jop s a x i + x i = _
  rw [jop_coord, add_mul, one_mul, add_right_comm]

private theorem jop_add_one_unit (s : ℕ) (a : K) (ha : a ≠ -1) : IsUnit (Jop s a + 1) := by
  apply (isUnit_iff_ker_eq_bot _).2
  apply ker_eq_bot'.2
  intro x hx
  funext i
  have aux (n : ℕ) (i : Fin s) (hi : s - i.val = n) : x i = 0 := by
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      have hz := congrFun hx i
      rw [jop_add_one_coord] at hz
      change _ = (0 : K) at hz
      split_ifs at hz with hj
      · rw [ih (s - (i.val + 1)) (by have := i.isLt; omega) ⟨i.val + 1, hj⟩ rfl, add_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left
          (by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using ha)
      · rw [add_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left
          (by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using ha)
  exact aux _ i rfl

private theorem jop_neg_one_pow_coord (s m : ℕ) (x : Fin s → K) (i : Fin s)
    (h : s ≤ i.val + m) : ((Jop s (-1 : K) + 1) ^ m) x i = 0 := by
  induction m generalizing x i with
  | zero => have := i.isLt; omega
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, jop_add_one_coord]
    simp only [neg_add_cancel, zero_mul, zero_add]
    split_ifs with hj
    · apply ih
      change s ≤ i.val + 1 + m
      omega
    · rfl

variable {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)

/-- Include the blocks whose labels are not `-1`, by extending by zero. -/
private noncomputable def regularExtend :
    (∀ i : {i // a i ≠ -1}, Fin (d i.val + 1) → K) →ₗ[K] (∀ i, Fin (d i + 1) → K) := by
  classical
  exact {
    toFun := fun x i => if h : a i ≠ -1 then x ⟨i, h⟩ else 0
    map_add' := fun x y => by funext i; by_cases h : a i = -1 <;> simp [h]
    map_smul' := fun c x => by funext i; by_cases h : a i = -1 <;> simp [h] }

/-- Project to the blocks whose labels are not `-1`. -/
private def regularProject :
    (∀ i, Fin (d i + 1) → K) →ₗ[K] (∀ i : {i // a i ≠ -1}, Fin (d i.val + 1) → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

private theorem regularProject_extend (x) : regularProject d a (regularExtend d a x) = x := by
  funext i
  change (regularExtend d a x) i.val = _
  simp [regularExtend, i.property]

private theorem regular_add_one_unit :
    IsUnit ((piMap fun i : {i // a i ≠ -1} => Jop (d i.val + 1) (a i.val)) + 1) := by
  classical
  apply (isUnit_iff_ker_eq_bot _).2 <| ker_eq_bot.2 ?_
  intro x y h
  funext i
  have hu := jop_add_one_unit (d i.val + 1) (a i.val) i.property
  have hinj := ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp hu)
  exact hinj (congrFun h i)

private theorem pi_add_one_pow_coord {ι : Type*} (s : ι → ℕ) (b : ι → K) (m : ℕ) (x) (i : ι) :
    (((piMap fun j => Jop (s j) (b j)) + 1) ^ m) x i = ((Jop (s i) (b i) + 1) ^ m) (x i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg (fun v : Fin (s i) → K => (Jop (s i) (b i) + 1) v) ih

/-- Once the exponent bounds all block sizes, the range of the shifted power is exactly the
regular coordinate subspace. In particular, these ranges have stabilized. -/
private theorem regularExtend_range (m : ℕ) (hm : ∀ i, d i + 1 ≤ m) :
    range (regularExtend d a) = range (((piMap fun i => Jop (d i + 1) (a i)) + 1) ^ m) := by
  classical
  let R := piMap fun i : {i // a i ≠ -1} => Jop (d i.val + 1) (a i.val)
  have hs := range_eq_top.mp ((isUnit_iff_range_eq_top _).mp ((regular_add_one_unit d a).pow m))
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hs x
    refine ⟨regularExtend d a y, ?_⟩
    funext i
    rw [pi_add_one_pow_coord (fun j => d j + 1) a]
    by_cases hi : a i ≠ -1
    · have h := congrFun hy ⟨i, hi⟩
      rw [pi_add_one_pow_coord (fun j : {i // a i ≠ -1} => d j.val + 1) (fun j => a j.val)] at h
      simpa [regularExtend, hi] using h
    · simp [regularExtend, not_ne_iff.mp hi]
  · rintro _ ⟨x, rfl⟩
    refine ⟨regularProject d a ((((piMap fun i => Jop (d i + 1) (a i)) + 1) ^ m) x), ?_⟩
    funext i
    by_cases hi : a i ≠ -1
    · simp [regularExtend, regularProject, hi]
    · rw [pi_add_one_pow_coord (fun j => d j + 1) a]
      have he : a i = -1 := not_ne_iff.mp hi
      have hz : ((Jop (d i + 1) (-1 : K) + 1) ^ m) (x i) = 0 :=
        funext fun j => jop_neg_one_pow_coord (d i + 1) m (x i) j (by have := hm i; omega)
      simp [regularExtend, he, hz]

/-- A reverser preserves the range of each shifted power. The identity
`e ((T + 1) x) = (T + 1) (e (T x))` avoids choosing an inverse for `T`. -/
private theorem rev_shift_range {V : Type*} [AddCommGroup V] [Module K V] (T : End K V)
    (e : V ≃ₗ[K] V) (he : ∀ x, T (e (T x)) = e x) (m : ℕ) (x : V) :
    e (((T + 1) ^ m) x) ∈ range ((T + 1) ^ m) := by
  have hstep (z : V) : e ((T + 1) z) = (T + 1) (e (T z)) := by
    change e (T z + z) = T (e (T z)) + e (T z)
    rw [map_add, he, add_comm]
  have hc : Commute T (T + 1) := (Commute.refl T).add_right (Commute.one_right T)
  induction m generalizing x with
  | zero => exact ⟨e x, rfl⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih (T x)
    have hc' : T (((T + 1) ^ m) x) = ((T + 1) ^ m) (T x) :=
      congrArg (fun f : End K V => f x) (hc.pow_right m).eq
    exact ⟨y, by rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hstep, hc', hy]⟩

/-- Restrict an invertible reversible product of labelled Jordan blocks to the labels different
from `-1`. The shift by one is invertible, and the restriction remains reversible. -/
private theorem regular_subfamily_restriction
    (hv : Rev (piMap fun i => Jop (d i + 1) (a i))) :
    let R := piMap fun i : {i // a i ≠ -1} => Jop (d i.val + 1) (a i.val)
    IsUnit (R + 1) ∧ Rev R := by
  classical
  let T := piMap fun i => Jop (d i + 1) (a i)
  let R := piMap fun i : {i // a i ≠ -1} => Jop (d i.val + 1) (a i.val)
  let E := regularExtend d a
  let P := regularProject d a
  change IsUnit (R + 1) ∧ Rev R
  refine ⟨regular_add_one_unit d a, ?_⟩
  obtain ⟨e, he⟩ := hv
  let m := ∑ i, (d i + 1)
  have hr : range E = range ((T + 1) ^ m) := regularExtend_range d a m fun i =>
    Finset.single_le_sum (f := fun j => d j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hmem (x) : e (E x) ∈ range E := by
    have hx : E x ∈ range E := ⟨x, rfl⟩
    rw [hr] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact rev_shift_range T e he m y
  let f := P.comp (e.toLinearMap.comp E)
  have hPE (x) : P (E x) = x := regularProject_extend d a x
  have hinj : Function.Injective E := (show Function.LeftInverse P E from hPE).injective
  have hf (x) : E (f x) = e (E x) := by
    obtain ⟨y, hy⟩ := hmem x
    change E (P (e (E x))) = e (E x)
    rw [← hy, hPE]
  have hfi : Function.Injective f := fun x y h => hinj (e.injective (by rw [← hf, ← hf, h]))
  have hTE (x) : T (E x) = E (R x) := by
    funext i
    change Jop (d i + 1) (a i) (regularExtend d a x i) = regularExtend d a (R x) i
    by_cases hi : a i = -1 <;> simp [regularExtend, hi, R, Pi.map]
  refine ⟨LinearEquiv.ofInjectiveEndo f hfi, fun x => hinj ?_⟩
  change E (R (f (R x))) = E (f x)
  rw [← hTE, hf, ← hTE, he, hf]

end UnipotentPair

namespace UnipotentPair
open Module LinearMap
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem intertwine_symm (e : V ≃ₗ[K] W) {A : End K V} {B : End K W}
    (h : ∀ x, e (A x) = B (e x)) (y : W) : e.symm (B y) = A (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

private theorem fac_push (e : V ≃ₗ[K] W) {A : End K V} {B : End K W}
    (h : ∀ x, e (A x) = B (e x)) (hf : Fac A) : Fac B := by
  obtain ⟨N, M, hn, hm, hnm⟩ := hf
  let g := e.conjRingEquiv
  have hg : g A = B := LinearMap.ext fun y => by
    change e (A (e.symm y)) = B y
    rw [h, e.apply_symm_apply]
  refine ⟨g N, g M, by rw [← map_pow, hn, map_zero], by rw [← map_pow, hm, map_zero], ?_⟩
  simpa only [map_mul, map_add, map_one, hg] using congrArg g hnm

private theorem rev_push (e : V ≃ₗ[K] W) {A : End K V} {B : End K W}
    (h : ∀ x, e (A x) = B (e x)) (hr : Rev A) : Rev B := by
  obtain ⟨j, hj⟩ := hr
  refine ⟨(e.symm.trans j).trans e, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  change B (e (j (e.symm (B (e x))))) = e (j (e.symm (e x)))
  rw [← h x]
  simp only [e.symm_apply_apply]
  rw [← h (j (A x)), hj]

private theorem fac_pi {ι : Type*} {P : ι → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module K (P i)] (A : ∀ i, End K (P i)) (hf : ∀ i, Fac (A i)) : Fac (piMap A) := by
  choose N M hn hm he using hf
  refine ⟨piMap N, piMap M, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (hn i) (x i)
  · exact LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (hm i) (x i)
  · exact LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (he i) (x i)

private theorem fac_prod {A : End K V} {B : End K W} (ha : Fac A) (hb : Fac B) :
    Fac (A.prodMap B) := by
  obtain ⟨N, M, hn, hm, he⟩ := ha
  obtain ⟨L, R, hl, hr, hf⟩ := hb
  refine ⟨N.prodMap L, M.prodMap R, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun hn x.1) (LinearMap.congr_fun hl x.2)
  · exact LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun hm x.1) (LinearMap.congr_fun hr x.2)
  · exact LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun he x.1) (LinearMap.congr_fun hf x.2)

private def splitEquiv {ι : Type*} (p : ι → Prop) [DecidablePred p] (P : ι → Type*)
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] :
    ((i : ι) → P i) ≃ₗ[K] (((i : {j // p j}) → P i.val) × ((i : {j // ¬ p j}) → P i.val)) where
  __ := Equiv.piEquivPiSubtypeProd p P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A diagonal compression preserves the quadratic equation, even though it need not preserve
square-zero increments. The equation alone will rule out a negative block of odd size. -/
private theorem compress_equation {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] (A : ∀ i, End K (P i))
    (N : End K (∀ i, P i)) (he : piMap A * N * piMap A - N = (piMap A - 1) ^ 2) (i : ι) :
    ∃ X : End K (P i), A i * X * A i - X = (A i - 1) ^ 2 := by
  classical
  let u := single K P i
  have ins (v : P i) : piMap A (u v) = u (A i v) := by
    funext j
    by_cases h : j = i
    · subst j; simp [u]
    · simp [u, Pi.single_eq_of_ne h]
  let X := proj i ∘ₗ N ∘ₗ u
  refine ⟨X, LinearMap.ext fun v => ?_⟩
  have hv := congrFun (LinearMap.congr_fun he (u v)) i
  simp only [pow_two, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, map_sub,
    Pi.sub_apply, ins] at hv ⊢
  simpa [u, X] using hv

private theorem jordan_coordinates (T : End K V) {n : ℕ} (d : Fin n → ℕ) (a : Fin n → K)
    (b : Basis (Σ i, Fin (d i + 1)) K V) (h0 : ∀ i, T (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    ∃ e : V ≃ₗ[K] ((i : Fin n) → Fin (d i + 1) → K),
      ∀ x, e (T x) = piMap (fun i => Jop (d i + 1) (a i)) (e x) := by
  let e := b.equivFun.trans (LinearEquiv.piCurry K fun i (_ : Fin (d i + 1)) => K)
  refine ⟨e, fun x => ?_⟩
  have h := T.toMatrix_mulVec_repr b b x
  rw [LinearMap.toMatrix_eq_blockDiagonal_jordanBlock d b T a h0 hs] at h
  funext i j
  change b.repr (T x) ⟨i, j⟩ = _
  rw [← congrFun h ⟨i, j⟩]
  change (∑ p : Σ l, Fin (d l + 1),
    Matrix.blockDiagonal' (fun l => jordanBlock (d l + 1) (a l)) ⟨i, j⟩ p * b.repr x p) =
    ∑ l, jordanBlock (d i + 1) (a i) j l * b.repr x ⟨i, l⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl.symm]
  · simp

end UnipotentPair

namespace UnipotentPair
open Module LinearMap

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem even_of_neg_block_equation (d : ℕ) (N : End K (Fin (d + 1) → K))
    (h : Jop (d + 1) (-1 : K) * N * Jop (d + 1) (-1 : K) - N =
      (Jop (d + 1) (-1 : K) - 1) ^ 2) : Even (d + 1) := by
  obtain ⟨hu, G, b, hc, hG, hz, hs⟩ := negJordan_minus_chain (K := K) d
  exact even_of_chain_anticommutator_eq_two G N b hz hs (NeZero.ne (2 : K))
    ((minus_one_chart_iff _ G hu hc hG N).mp h)

private theorem fac_neg_block (d : ℕ) (he : Even (d + 1)) : Fac (Jop (d + 1) (-1 : K)) := by
  obtain ⟨hu, G, b, hc, hG, hz, hs⟩ := negJordan_minus_chain (K := K) d
  obtain ⟨N, hn, heq⟩ := exists_sq_zero_chain_anticommutator_eq_two G b hz hs he
  exact (fac_iff_exists_sq_zero _).mpr ⟨N, hn, (minus_one_chart_iff _ G hu hc hG N).mpr heq⟩

private theorem block_criterion {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K) :
    let T := piMap fun i => Jop (d i + 1) (a i)
    Fac T ↔ Rev T ∧ ∀ i, a i = -1 → Even (d i + 1) := by
  classical
  let V (i : Fin k) := Fin (d i + 1) → K
  let A (i : Fin k) := Jop (d i + 1) (a i)
  let T := piMap A
  constructor
  · intro hf
    refine ⟨rev_of_fac T hf, ?_⟩
    obtain ⟨N, _, hE⟩ := (fac_iff_exists_sq_zero T).mp hf
    intro i hi
    obtain ⟨X, hX⟩ := compress_equation A N hE i
    apply even_of_neg_block_equation (d i) X
    simpa only [A, hi] using hX
  · rintro ⟨hrev, hneg⟩
    let p (i : Fin k) := a i ≠ -1
    let R := piMap fun j : {i // p i} => A j.val
    let S := piMap fun j : {i // ¬ p i} => A j.val
    obtain ⟨hr₁, hR⟩ := regular_subfamily_restriction d a hrev
    have hfr : Fac R := regularChart_sufficiency R hr₁ hR
    have hfs : Fac S := by
      apply fac_pi
      intro j
      have hj : a j.val = -1 := not_not.mp j.property
      change Fac (Jop (d j.val + 1) (a j.val))
      rw [hj]
      exact fac_neg_block _ (hneg _ hj)
    let e := splitEquiv (K := K) p V
    have hc (x) : e (T x) = (R.prodMap S) (e x) := rfl
    exact fac_push e.symm (intertwine_symm e hc) (fac_prod hfr hfs)

variable {V : Type*} [AddCommGroup V] [Module K V]

omit [NeZero (2 : K)] in
private theorem rev_unit_iff (A : (End K V)ˣ) : Rev (A : End K V) ↔
    ∃ e : V ≃ₗ[K] V, ∀ x, e ((A : End K V) x) = (↑(A⁻¹) : End K V) (e x) := by
  have h₁ (x : V) : (↑(A⁻¹) : End K V) ((A : End K V) x) = x :=
    LinearMap.congr_fun (Units.inv_mul A) x
  have h₂ (x : V) : (A : End K V) ((↑(A⁻¹) : End K V) x) = x :=
    LinearMap.congr_fun (Units.mul_inv A) x
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x => (h₁ _).symm.trans (congrArg (↑(A⁻¹) : End K V) (he x))⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun x => by rw [he, h₂]⟩

end UnipotentPair

namespace Module.End
open UnipotentPair
variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

/-- **Products of two index-two unipotents in a Jordan basis.**
Let $A$ be invertible over a field of characteristic different from two and let a finite
Jordan basis of $A$ be given. Then $A=(I+N)(I+M)$ with $N^2=M^2=0$ if and only if $A$ is
similar to its inverse and every Jordan block at $-1$ has even size. This is a condition on
each block, not on the multiplicity of its size. Identity factors are allowed.

Source: C. de Seguins Pazzis, *Products of involutions in the stable general linear group*,
J. Algebra 530 (2019), 235–289, [DOI](https://doi.org/10.1016/j.jalgebra.2019.04.009), read in
[arXiv:1808.01579v1, Theorem 1.2(ii), p. 6](https://arxiv.org/pdf/1808.01579v1#page=6).
There it is recalled with a citation to J. D. Botha (2010), which was not read.
The matrix criterion is stated there without assuming splitting; the declaration is that
criterion for the matrix of $A$ in a given Jordan basis. -/
public theorem exists_mul_unipotents_iff_of_jordanBasis (A : (End K V)ˣ) {k : ℕ}
    (d : Fin k → ℕ) (a : Fin k → K) (b : Basis (Σ i, Fin (d i + 1)) K V)
    (h0 : ∀ i, (A : End K V) (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), (A : End K V) (b ⟨i, j.succ⟩) =
      a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    (∃ N M : End K V, N ^ 2 = 0 ∧ M ^ 2 = 0 ∧ (1 + N) * (1 + M) = (A : End K V)) ↔
      (∃ e : V ≃ₗ[K] V, ∀ x, e ((A : End K V) x) = (↑(A⁻¹) : End K V) (e x)) ∧
        ∀ i, a i = -1 → Even (d i + 1) := by
  obtain ⟨e, he⟩ := jordan_coordinates (A : End K V) d a b h0 hs
  rw [← rev_unit_iff]
  constructor
  · intro h
    obtain ⟨hr, hp⟩ := (block_criterion d a).mp (fac_push e he h)
    exact ⟨rev_push e.symm (intertwine_symm e he) hr, hp⟩
  · rintro ⟨hr, hp⟩
    exact fac_push e.symm (intertwine_symm e he) ((block_criterion d a).mpr ⟨rev_push e he hr, hp⟩)

/-- **Two unipotent factors for an invertible split operator in characteristic other than two.**
Let $A$ be an invertible endomorphism of a finite-dimensional space over a field of
characteristic other than two, with split characteristic polynomial. Then $A$ is a product
of two factors with square-zero increments from the identity exactly when $A$ is similar to
its inverse and admits a Jordan basis in which the $-1$ blocks all have even size.

Source: C. de Seguins Pazzis, *Products of involutions in the stable general linear group*,
J. Algebra 530 (2019), 235–289, [DOI](https://doi.org/10.1016/j.jalgebra.2019.04.009), read in
[arXiv:1808.01579v1, Theorem 1.2(ii), p. 6](https://arxiv.org/pdf/1808.01579v1#page=6),
for the matrix criterion without a splitting assumption, recalled there with a citation to
J. D. Botha (2010), which was not read. The declaration is that criterion for an endomorphism of
a finite-dimensional space whose characteristic polynomial splits. -/
public theorem exists_mul_unipotents_iff_of_charpoly_splits [FiniteDimensional K V]
    (A : (End K V)ˣ) (hsplit : (A : End K V).charpoly.Splits) :
    (∃ N M : End K V, N ^ 2 = 0 ∧ M ^ 2 = 0 ∧ (1 + N) * (1 + M) = (A : End K V)) ↔
      (∃ e : V ≃ₗ[K] V, ∀ x, e ((A : End K V) x) = (↑(A⁻¹) : End K V) (e x)) ∧
        ∃ (k : ℕ) (d : Fin k → ℕ) (a : Fin k → K) (b : Basis (Σ i, Fin (d i + 1)) K V),
          (∀ i, (A : End K V) (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩) ∧
          (∀ i (j : Fin (d i)), (A : End K V) (b ⟨i, j.succ⟩) =
            a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) ∧ ∀ i, a i = -1 → Even (d i + 1) := by
  constructor
  · intro h
    obtain ⟨k, d, a, b, hz, hs, _⟩ := (A : End K V).exists_jordanBasis_of_charpoly_splits hsplit
    obtain ⟨hr, hp⟩ := (exists_mul_unipotents_iff_of_jordanBasis A d a b hz hs).mp h
    exact ⟨hr, k, d, a, b, hz, hs, hp⟩
  · rintro ⟨hr, k, d, a, b, hz, hs, hp⟩
    exact (exists_mul_unipotents_iff_of_jordanBasis A d a b hz hs).mpr ⟨hr, hp⟩

end Module.End
