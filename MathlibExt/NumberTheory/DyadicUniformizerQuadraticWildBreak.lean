/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.UpperRamificationGroups
public import MathlibExt.RingTheory.DedekindDomain.DiscriminantTower
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Tactic

/-!
# The wild break of a quadratic uniformizer extension

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 8, Exercise 8-2.
-/

namespace Ideal
open _root_.Algebra Module Polynomial IsDiscreteValuationRing IsLocalRing
private lemma tame {k G : Type*} [Field k] [Group G] (χ : G →* kˣ) :
    (∀ g h,
        (χ (g * h) : k) - 1 =
          ((χ g : k) - 1) + ((χ h : k) - 1) + ((χ g : k) - 1) * ((χ h : k) - 1)) ∧
      ((∀ g h, (χ (g * h) : k) - 1 = ((χ g : k) - 1) + ((χ h : k) - 1)) ↔ χ = 1) := by
  have e (g h : G) :
    (χ (g * h) : k) - 1 =
      ((χ g : k) - 1) + ((χ h : k) - 1) + ((χ g : k) - 1) * ((χ h : k) - 1) :=
    by rw [map_mul, Units.val_mul]; ring
  refine ⟨e, ?_, ?_⟩
  · intro add; ext g; change (χ g : k) = 1; have eq := e g g; rw [add] at eq
    have z : ((χ g : k) - 1) ^ 2 = 0 := by linear_combination -eq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · rintro rfl; simp

private lemma powerDiscr {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] (P : PowerBasis A B) {d : A} (m : minpoly A P.gen = X ^ 2 - C d) :
    P.dim = 2 ∧ norm A P.gen = -d ∧ Algebra.discr A P.basis = 4 * d := by
  classical
  have dim := P.natDegree_minpoly; rw [m, natDegree_X_pow_sub_C] at dim
  have sq : P.gen ^ 2 = algebraMap A B d := by
    have eq := minpoly.aeval A P.gen
    rw [m, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at eq; exact eq
  let b := P.basis.reindex (finCongr dim.symm)
  have bv (i : Fin 2) : b i = P.gen ^ i.val := by simp [b]
  have M : leftMulMatrix b P.gen = !![0, d; 1, 0] := by
    have c (i : Fin 2) : P.gen * b i = ![b 1, d • b 0] i := by
      fin_cases i <;> simp [bv, Algebra.smul_def, ← sq, ← pow_two]
    ext i j; rw [leftMulMatrix_eq_repr_mul, c]; fin_cases i <;> fin_cases j <;> simp
  let _dyadicBreakFreeBasis : Module.Free A B := Module.Free.of_basis b
  let _dyadicBreakFiniteBasis : Module.Finite A B := Module.Finite.of_basis b
  have tr0 : trace A B 1 = 2 := by
    rw [show (1 : B) = algebraMap A B 1 from (map_one _).symm, trace_algebraMap,
      P.finrank, ← dim]
    simp
  have tr1 : trace A B P.gen = 0 := by
    rw [trace_eq_matrix_trace b, M, Matrix.trace_fin_two]; simp
  have Tr : Algebra.traceMatrix A b = !![2, 0; 0, 2 * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, bv, ← pow_two, sq, tr0,
        tr1, trace_algebraMap, P.finrank, ← dim]
  refine ⟨dim.symm, ?_, ?_⟩
  · rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, m, ← dim]; simp
  · rw [← Algebra.discr_reindex A P.basis (finCongr dim.symm)]; rw [← Basis.coe_reindex]
    change Algebra.discr A b = _; rw [Algebra.discr_def, Tr, Matrix.det_fin_two]; simp
    ring

variable {A K B L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra A B] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower A B L] [IsIntegralClosure B A L] [Module.IsTorsionFree A B]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

omit [CharZero A] in
private lemma arithmetic (π : A) (prime : Prime π) (u v : Aˣ) (e : ℕ)
    (two : (2 : A) = v.val * π ^ e) (θ : B) (sq : θ ^ 2 = algebraMap A B (u.val * π))
    (gen : Algebra.adjoin K {algebraMap B L θ} = ⊤) :
    let d := u.val * π
    ∃ P : PowerBasis A B,
      P.gen = θ ∧
        minpoly A θ = X ^ 2 - C d ∧
          Algebra.discr A P.basis = 4 * d ∧
            norm A θ = -d ∧ differentIdeal A B = Ideal.span {2 * θ} := by
  classical
  intro d; let z := algebraMap B L θ
  have iz : IsIntegral A z :=
    ⟨X ^ 2 - C d, monic_X_pow_sub_C _ (by decide), by
      change aeval z (X ^ 2 - C d) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      exact
        (map_pow (algebraMap B L) θ 2).symm.trans
          ((congrArg (algebraMap B L) sq).trans
            (IsScalarTower.algebraMap_apply A B L d).symm)⟩
  have ei : (X ^ 2 - C d).IsEisensteinAt (Ideal.span { π }) := by
    have dm := monic_X_pow_sub_C (R := A) d (by decide : 2 ≠ 0)
    refine
      ⟨by
        rw [dm.leadingCoeff, mem_span_singleton]
        exact prime.not_isUnit ∘ isUnit_of_dvd_one, ?_, ?_⟩
    · intro n hn; rw [natDegree_X_pow_sub_C] at hn
      interval_cases n <;> simp [coeff_X_pow, coeff_C, d]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [coeff_sub, coeff_X_pow, coeff_C_zero, show ¬(0 : ℕ) = 2 by decide,
        ite_false, zero_sub, dvd_neg]
      change ¬π ^ 2 ∣ u.val * π; rw [u.isUnit.dvd_mul_left]
      exact fun h =>
        prime.not_isUnit
          (isUnit_of_dvd_one
            (by
              obtain ⟨a, eq⟩ := h
              exact
                ⟨a,
                  mul_left_cancel₀ prime.ne_zero
                    (by linear_combination eq : π * 1 = π * (π * a))⟩))
  let D := algebraMap A K d; let f : K[X] := X ^ 2 - C D; let g : A[X] := X ^ 2 - C d
  have mf : f.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have mg : g.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have ir :=
    ei.irreducible ((Ideal.span_singleton_prime prime.ne_zero).mpr prime) mg.isPrimitive
      (by rw [natDegree_X_pow_sub_C]; decide)
  have fi : Irreducible f := by
    simpa [f, D, g] using (mg.irreducible_iff_irreducible_map_fraction_map (K := K)).mp ir
  have ev : aeval z f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    convert (map_pow (algebraMap B L) θ 2).symm.trans (congrArg (algebraMap B L) sq) using
      1
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  let P := PowerBasis.ofAdjoinEqTop (iz.tower_top (A := K)) gen
  have pz : P.gen = z := PowerBasis.ofAdjoinEqTop_gen ..
  have minK : minpoly K z = f := (minpoly.eq_of_irreducible_of_monic fi ev mf).symm
  have minA : minpoly A z = g := by
    apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K iz, minK]; simp [f, D, g]
  have disc := (powerDiscr P (d := D) (by rw [pz, minK])).2.2
  let s := Algebra.adjoin A { z }
  have reach (x : B) : algebraMap B L x ∈ s := by
    have h :=
      Algebra.discr_mul_isIntegral_mem_adjoin (B := P) K (pz ▸ iz)
        (IsIntegral.algebraMap (B := L) (IsIntegralClosure.isIntegral A L x))
    rw [disc, pz] at h
    let w := v ^ 2 * u
    have sc : (4 : K) * D = algebraMap A K (w.val * π ^ (2 * e + 1)) := by
      rw [show (4 : K) = (algebraMap A K (2 : A)) ^ 2 by
      rw [map_ofNat]; norm_num, two]
      simp only [w, D, d, map_pow, map_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        pow_succ π (2 * e), pow_mul]
      ring
    rw [sc, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A K L, map_mul] at h
    have m := s.mul_mem (s.algebraMap_mem w.inv) h
    rw [← mul_assoc, ← mul_assoc, ← map_mul, w.inv_val, map_one, one_mul] at m
    apply
      mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (n := 2 * e + 1) (B :=
        P) prime (pz ▸ iz)
        (IsIntegral.algebraMap (B := L) (IsIntegralClosure.isIntegral A L x)) _ _
    · simpa only [pz, Algebra.smul_def] using m
    · rwa [pz, minA]
  have top : Algebra.adjoin A { θ } = ⊤ := by
    apply top_unique; intro x _
    have mem := reach x; change algebraMap B L x ∈ Algebra.adjoin A { z } at mem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at mem; obtain ⟨p, eq⟩ := mem
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact
      ⟨p,
        (IsFractionRing.injective B L)
          (by
            change algebraMap B L (aeval θ p) = _; rw [← aeval_algebraMap_apply]
            exact eq)⟩
  let T := PowerBasis.ofAdjoinEqTop' (IsIntegralClosure.isIntegral A L θ) top
  have tθ : T.gen = θ := PowerBasis.ofAdjoinEqTop'_gen ..
  have im : minpoly A θ = g := by
    rw [←
      minpoly.algHom_eq (f := (IsScalarTower.toAlgHom A B L))
        (IsFractionRing.injective B L)]
    exact minA
  have info := powerDiscr T (d := d) (by rw [tθ, im])
  refine ⟨T, tθ, im, info.2.2, tθ ▸ info.2.1, ?_⟩
  have dif := conductor_mul_differentIdeal A K L θ gen
  rw [conductor_eq_top_of_adjoin_eq_top top, Ideal.top_mul, im] at dif
  simpa [g, derivative_sub, derivative_X_pow, map_ofNat, one_add_one_eq_two] using dif

private lemma upperStep {T : Type*} [CommRing T] (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G T] (P : Ideal T) (b : ℕ)
    (low : ∀ i : ℕ, ramificationGroup G P i = if i ≤ b then ⊤ else ⊥) :
    ∀ t : ℝ, 0 ≤ t → upperRamificationGroup G P t = if t ≤ b then ⊤ else ⊥ := by
  classical
  have phil := herbrandFunction_natCast_add_one G P b
  have card (i : ℕ) (le : i ≤ b) : Nat.card (ramificationGroup G P i) = Nat.card G := by
    rw [low, ite_eq_left le, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have z : Nat.card (ramificationGroup G P 0) = Nat.card G := card 0 (Nat.zero_le _)
  rw [Finset.sum_congr rfl
      (fun i hi => congrArg (Nat.cast : ℕ → ℝ) (card i (by simpa using hi))),
    z] at phil
  have nz : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  have phi : herbrandFunction G P b = b := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at phil
    field_simp at phil; linarith
  have psi : herbrandPsi G P b = b := by
    conv_lhs => rw [← phi, herbrandPsi_herbrandFunction]
  intro t ht; let s := herbrandPsi G P t
  have sp : 0 ≤ s := by
    have h := (strictMono_herbrandPsi G P).monotone ht
    rwa [herbrandPsi_of_le_zero G P le_rfl] at h
  have le : s ≤ b ↔ t ≤ b := by
    change herbrandPsi G P t ≤ _ ↔ _
    conv_lhs => rhs; rw [← psi]
    exact (strictMono_herbrandPsi G P).le_iff_le
  rw [upperRamificationGroup_eq]; change ramificationGroup G P ⌈s⌉ = _
  have ceil : 0 ≤ ⌈s⌉ := Int.ceil_nonneg sp; lift ⌈s⌉ to ℕ using ceil with n hn; rw [low]
  have hn' : n ≤ b ↔ t ≤ b := by
    rw [← le]
    have e := (Int.ceil_le (a := s) (z := (b : ℤ))); rw [← hn] at e; exact_mod_cast e
  split_ifs <;> tauto

omit [CharZero A] in
private lemma rootInfo [CharZero B] (π : A) (prime : Prime π) (u : Aˣ) (θ : B)
    (sq : θ ^ 2 = algebraMap A B (u.val * π)) (P : PowerBasis A B) (gen : P.gen = θ)
    (minp : minpoly A θ = X ^ 2 - C (u.val * π)) (nm : norm A θ = -(u.val * π)) :
    maximalIdeal B = Ideal.span { θ } ∧
      θ ≠ 0 ∧
        ¬IsUnit θ ∧ ∃ σ : B ≃ₐ[A] B, σ θ = -θ ∧ σ ≠ 1 ∧ ∀ τ : B ≃ₐ[A] B, τ = 1 ∨ τ = σ := by
  have z : θ ≠ 0 := by
    intro eq; have h := sq
    rw [eq, zero_pow (by decide : 2 ≠ 0), eq_comm,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)] at h
    exact (mul_ne_zero u.ne_zero prime.ne_zero) h
  have n : ¬IsUnit θ := by
    intro unit; have h := unit.map (norm A : B →* A)
    rw [nm, IsUnit.neg_iff] at h; exact prime.not_isUnit (isUnit_of_mul_isUnit_right h)
  have max : maximalIdeal B = Ideal.span { θ } := by
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr n); intro x hx
    obtain ⟨f, deg, eq⟩ := P.exists_eq_aeval x
    rw [← P.natDegree_minpoly, gen, minp, natDegree_X_pow_sub_C] at deg
    let a := f.coeff 0; let b := f.coeff 1
    have r : x = algebraMap A B a + algebraMap A B b * θ := by
      rw [eq, gen, aeval_eq_sum_range' deg]
      simp [a, b, Finset.sum_range_succ, Algebra.smul_def]
    have no : ¬IsUnit a := by
      intro ua
      apply
        (show ¬IsUnit (algebraMap A B a) from fun v =>
            (maximalIdeal.isMaximal B).ne_top
              (Ideal.eq_top_of_isUnit_mem _
                ((maximalIdeal B).sub_mem hx
                    ((maximalIdeal B).mul_mem_left (algebraMap A B b) n) |>
                  fun h => by rwa [r, add_sub_cancel_right] at h)
                v))
          (ua.map (algebraMap A B))
    have d : π ∣ a :=
      Ideal.mem_span_singleton.mp
        ((prime.irreducible.maximalIdeal_eq) ▸ (show a ∈ maximalIdeal A from no))
    obtain ⟨l, hl⟩ := d; rw [r, Ideal.mem_span_singleton, hl, map_mul]
    apply dvd_add _ (dvd_mul_left ..); apply dvd_mul_of_dvd_left
    have rel : algebraMap A B π = algebraMap A B u.inv * θ ^ 2 := by
      rw [sq, ← map_mul, ← mul_assoc, u.inv_val, one_mul]
    rw [rel]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have root : aeval (-θ) (minpoly A P.gen) = 0 := by
    rw [gen, minp, map_sub, map_pow, aeval_X, aeval_C, even_two.neg_pow, sq, sub_self]
  let f := P.lift (-θ) root
  have fθ : f θ = -θ := (congrArg f gen).symm.trans (P.lift_gen _ root)
  have ff : f.comp f = AlgHom.id A B :=
    P.algHom_ext (by change f (f P.gen) = P.gen; rw [gen, fθ, map_neg, fθ, neg_neg])
  let σ := AlgEquiv.ofAlgHom f f ff ff; have σθ : σ θ = -θ := fθ
  have non : σ ≠ 1 := by
    intro one; have h := σθ; rw [one, AlgEquiv.one_apply] at h
    apply z
    exact
      (mul_eq_zero.mp (show (2 : B) * θ = 0 by linear_combination h)).resolve_left
        (by norm_num)
  refine ⟨max, z, n, σ, σθ, non, ?_⟩; intro τ
  have h : (τ θ) ^ 2 = θ ^ 2 := by rw [← map_pow, sq, τ.commutes]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with same | neg
  · left; have eq : τ.toAlgHom = AlgHom.id A B := P.algHom_ext (by rw [gen]; exact same)
    exact AlgEquiv.ext (fun x => congrArg (fun f : B →ₐ[A] B => f x) eq)
  · right
    have eq : τ.toAlgHom = σ.toAlgHom :=
      P.algHom_ext (by rw [gen]; exact neg.trans σθ.symm)
    exact AlgEquiv.ext (fun x => congrArg (fun f : B →ₐ[A] B => f x) eq)

omit [CharZero A] in
private lemma result [CharZero B] [Module.Finite A B] [Finite (B ≃ₐ[A] B)] (π : A)
    (prime : Prime π) (u v : Aˣ) (e : ℕ) (ep : 0 < e) (two : (2 : A) = v.val * π ^ e)
    (θ : B) (sq : θ ^ 2 = algebraMap A B (u.val * π))
    (gen : Algebra.adjoin K {algebraMap B L θ} = ⊤) :
    let G := B ≃ₐ[A] B
    let m := maximalIdeal B
    let c : B := algebraMap A B (-(v * u⁻¹ ^ e).val)
    Nat.card G = 2 ∧
      m = Ideal.span { θ } ∧
        differentIdeal A B = Ideal.span {2 * θ} ∧
          discriminantIdeal A B = (Ideal.span { π }) ^ (2 * e + 1) ∧
            (∀ n : ℕ, ramificationGroup G m n = if n ≤ 2 * e then ⊤ else ⊥) ∧
              (∀ t : ℝ,
                  0 ≤ t →
                    upperRamificationGroup G m t = if t ≤ (2 * e : ℕ) then ⊤ else ⊥) ∧
                ∃ σ : G,
                  σ ≠ 1 ∧
                    σ θ = -θ ∧
                      σ θ - θ = c * θ ^ (2 * e + 1) ∧
                        residue B c ≠ 0 ∧ residue B (-(2 : B)) = 0 := by
  classical
  intro G m c
  obtain ⟨P, pθ, pm, disc, norm, dif⟩ :=
    arithmetic (K := K) (L := L) π prime u v e two θ sq gen
  obtain ⟨unif, nz, non, σ, neg, σne, all⟩ := rootInfo π prime u θ sq P pθ pm norm
  have pair : Nat.card G = 2 :=
    Nat.card_eq_two_iff.mpr
      ⟨1, σ, Ne.symm σne,
        Set.eq_univ_of_forall
          (fun τ => (all τ).imp_right (fun eq => Set.mem_singleton_iff.mpr eq))⟩
  have unit : IsUnit c := ((v * u⁻¹ ^ e).isUnit.neg).map (algebraMap A B)
  have coef : -θ - θ = c * θ ^ (2 * e + 1) := by
    have p2 : (2 : B) = algebraMap A B v.val * (algebraMap A B π) ^ e := by
      simpa only [map_ofNat, map_mul, map_pow] using congrArg (algebraMap A B) two
    have eq : (algebraMap A B u.inv) * (θ ^ 2) = algebraMap A B π := by
      rw [sq, ← map_mul, ← mul_assoc, u.inv_val, one_mul]
    change _ = algebraMap A B (-((v * u⁻¹ ^ e) : Aˣ).val) * _
    rw [map_neg, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, pow_succ,
      pow_mul]
    rw [show -θ - θ = -(2 : B) * θ by ring, p2, ← eq, mul_pow,
      show (↑u⁻¹ : A) = u.inv from rfl]
    ring
  have lower (n : ℕ) : ramificationGroup G m n = if n ≤ 2 * e then ⊤ else ⊥ := by
    have member : σ ∈ ramificationGroup G m n ↔ n ≤ 2 * e := by
      rw [mem_ramificationGroup_iff_of_adjoin_eq_top (A := A) (x := θ)
          (pθ ▸ P.adjoin_gen_eq_top),
        show m = Ideal.span { θ } from unif, span_singleton_pow, mem_span_singleton]
      change θ ^ ((↑n + 1 : ℤ).toNat) ∣ σ θ - θ ↔ n ≤ 2 * e
      rw [neg, coef, unit.dvd_mul_left, pow_dvd_pow_iff nz non]; omega
    split_ifs with h
    · apply top_unique; intro τ _; rcases all τ with one | other
      · exact one ▸ Subgroup.one_mem _
      · exact other ▸ member.mpr h
    · apply bot_unique; intro τ ht; rcases all τ with one | other
      · exact Subgroup.mem_bot.mpr one
      · exact (h (member.mp (other ▸ ht))).elim
  have dI : discriminantIdeal A B = (Ideal.span { π }) ^ (2 * e + 1) := by
    let _dyadicBreakFree : Module.Free A B := Module.Free.of_basis P.basis
    have dim := (powerDiscr P (by rw [pθ, pm])).1
    have rank : finrank A B = 2 := P.finrank.trans dim
    rw [discriminantIdeal_eq_spanNorm, dif, spanNorm_singleton, Algebra.intNorm_eq_norm,
      map_mul, show (2 : B) = algebraMap A B 2 from (map_ofNat _ _).symm,
      Algebra.norm_algebraMap, rank, norm, two, span_singleton_pow,
      span_singleton_eq_span_singleton]
    let w : Aˣ := -(v ^ 2 * u); apply Associated.symm; refine ⟨w, ?_⟩
    change π ^ (2 * e + 1) * (-(v ^ 2 * u : Aˣ)).val = _
    rw [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, pow_succ,
      Nat.mul_comm 2 e, pow_mul]
    ring
  have r0 : residue B (-(2 : B)) = 0 := by
    rw [map_neg, neg_eq_zero, ← RingHom.mem_ker, ker_residue, unif, mem_span_singleton]
    have p2 : (2 : B) * θ = -c * θ ^ (2 * e + 1) := by linear_combination -coef
    have h : (2 : B) = -c * θ ^ (2 * e) :=
      mul_right_cancel₀ nz (by rw [p2, pow_succ, mul_assoc])
    rw [h]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact
    ⟨pair, unif, dif, dI, lower, upperStep G m (2 * e) lower, σ, σne, neg, neg ▸ coef,
      (unit.map (residue B)).ne_zero, r0⟩

omit [CharZero A] in
/-- **The wild ramification break of a dyadic uniformizer square root.**
Adjoin a square root of a unit times a uniformizer in a dyadic local field. If the valuation
of two in the base is e, the lower and upper ramification groups are the full group of order
two through index twice e, and are trivial above it. The new uniformizer generates the
maximal ideal. The different is generated by twice the new uniformizer, and the relative
discriminant ideal is the base maximal ideal to the power two e plus one. The first nonzero
coefficient for the nontrivial automorphism is minus two divided by the e-th power of the
square of the new uniformizer, an integral unit. At index zero the coefficient is zero.
For any tame character, subtracting one gives an additive character exactly when the tame
character is trivial.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 8-2, p. 152, and the ramification coefficient on pp. 130–131.
The break and ideals are derived here. At index zero the trivial tame character is the only one for
which subtracting one is additive.
-/
public theorem dyadic_uniformizer_quadratic_wild_break [CharZero B] [Module.Finite A B]
    [Finite (B ≃ₐ[A] B)] (π : A) (prime : Prime π) (u v : Aˣ) (e : ℕ) (ep : 0 < e)
    (two : (2 : A) = v.val * π ^ e) (θ : B) (sq : θ ^ 2 = algebraMap A B (u.val * π))
    (gen : Algebra.adjoin K {algebraMap B L θ} = ⊤) :
    let G := B ≃ₐ[A] B
    let m := maximalIdeal B
    let c : B := algebraMap A B (-(v * u⁻¹ ^ e).val)
    (Nat.card G = 2 ∧
        m = Ideal.span { θ } ∧
          differentIdeal A B = Ideal.span {2 * θ} ∧
            discriminantIdeal A B = (Ideal.span { π }) ^ (2 * e + 1) ∧
              (∀ n : ℕ, ramificationGroup G m n = if n ≤ 2 * e then ⊤ else ⊥) ∧
                (∀ t : ℝ,
                    0 ≤ t →
                      upperRamificationGroup G m t = if t ≤ (2 * e : ℕ) then ⊤ else ⊥) ∧
                  ∃ σ : G,
                    σ ≠ 1 ∧
                      σ θ = -θ ∧
                        σ θ - θ = c * θ ^ (2 * e + 1) ∧
                          residue B c ≠ 0 ∧ residue B (-(2 : B)) = 0) ∧
      (∀ {k H : Type*} [Field k] [Group H] (χ : H →* kˣ),
        (∀ g h,
            (χ (g * h) : k) - 1 =
              ((χ g : k) - 1) + ((χ h : k) - 1) + ((χ g : k) - 1) * ((χ h : k) - 1)) ∧
          ((∀ g h, (χ (g * h) : k) - 1 = ((χ g : k) - 1) + ((χ h : k) - 1)) ↔ χ = 1)) :=
  ⟨result (K := K) π prime u v e ep two θ sq gen, fun χ => tame χ⟩


end Ideal
