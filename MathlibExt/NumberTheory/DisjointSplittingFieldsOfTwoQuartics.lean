/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.Tactic

/-! # The disjoint splitting fields of two quartics with linear coefficient twenty-four -/

namespace MetaMathlibExt
open Polynomial NumberField Ideal Module Equiv
open scoped NumberField Pointwise
private abbrev firstQ {R : Type*} [Ring R] (x : R) :=
  x ^ 4 + 24 * x + 36

private abbrev secondQ {R : Type*} [Ring R] (x : R) :=
  x ^ 4 + 24 * x + 73

open Matrix
private abbrev companion : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -36; 1, 0, 0, -24; 0, 1, 0, 0; 0, 0, 1, 0]

private lemma vandSquare {K : Type*} [Field K] [CharZero K] (u : Fin 4 → K)
    (I : Function.Injective u) (F : ∀ i, firstQ (u i) = 0) :
    (vandermonde u).det ^ 2 = (1728 : K) ^ 2 := by
  classical
  let V := vandermonde u; let σ := Int.castRingHom K
  have D : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr I)
  have prod : SemiconjBy V (companion.map σ) (diagonal u) := by
    ext i j; rw [Matrix.mul_apply, Matrix.diagonal_mul];
    change ∑ k, u i ^ k.val * σ (companion k j) = _
    simp only [V, vandermonde_apply, Fin.sum_univ_succ];
    fin_cases j <;> norm_num [companion, σ] <;>
      first
      | linear_combination -(F i)
      | ring
  have tr (n : ℕ) : ∑ k, u k ^ n = σ ((companion ^ n).trace) := by
    have T := prod.pow_right n; change V * (_ ^ n) = _ ^ n * V at T
    have U := congrArg (fun m : Matrix (Fin 4) (Fin 4) K ↦ (m * V⁻¹).trace) T
    rw [Matrix.trace_conj ((Matrix.isUnit_iff_isUnit_det V).mpr D), mul_assoc,
      Matrix.mul_nonsing_inv V D, mul_one, Matrix.diagonal_pow, Matrix.trace_diagonal] at U
    rw [AddMonoidHom.map_trace, Matrix.map_pow]; exact U.symm
  let G : Matrix (Fin 4) (Fin 4) ℤ :=
    !![4, 0, 0, -72; 0, 0, -72, -144; 0, -72, -144, 0; -72, -144, 0, 1728]
  have gram : Vᵀ * V = G.map σ := by
    ext i j; rw [vandermonde_transpose_mul_vandermonde, tr]; change σ _ = σ _; congr 1
    fin_cases i <;> fin_cases j <;> decide +kernel
  have detG : G.det = 1728 ^ 2 := by decide +kernel
  have X := congrArg Matrix.det gram; rw [det_mul, det_transpose, ← pow_two] at X
  change V.det ^ 2 = (σ.mapMatrix G).det at X; rw [← σ.map_det, detG, map_pow, map_ofNat] at X
  exact X

open Classical in
private lemma evenImage {f : ℚ[X]} (hF : f = firstQ X) (c : Fintype.card (f.rootSet ℂ) = 4)
    [Fact ((f.map (algebraMap ℚ ℂ)).Splits)] :
    (Gal.galActionHom f ℂ).range ≤ alternatingGroup (f.rootSet ℂ) := by
  rintro π ⟨τ, rfl⟩; let L := f.SplittingField; let b := Gal.rootsEquivRootsAux f ℂ
  let π := Gal.galActionHom f ℂ τ; let e := Fintype.equivFinOfCardEq c
  let u (i : Fin 4) : L := (b.symm (e.symm i)).val; let ρ := e.permCongr π;
  let V := vandermonde u
  have F (i : Fin 4) : firstQ (u i) = 0 := by
    have H := aeval_eq_zero_of_mem_rootSet (b.symm (e.symm i)).property;
    change aeval (u i) f = 0 at H; have Q : aeval (u i) (firstQ (X : ℚ[X])) = 0 := hF ▸ H;
    simpa only [firstQ, map_add, map_mul, map_pow, map_ofNat, aeval_X] using Q
  have D := vandSquare u (fun i j h ↦ e.symm.injective (b.symm.injective (Subtype.ext h))) F
  have fixed : τ V.det = V.det := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp D with h | h <;> change V.det = _ at h <;> rw [h] <;>
      simp [map_ofNat]
  have m : V.map τ = V.submatrix ρ id := by
    ext i j; change τ (u i ^ j.val) = u (ρ i) ^ j.val; rw [map_pow]; congr 1
    change τ (b.symm (e.symm i)).val = (b.symm (e.symm (e (π (e.symm i))))).val
    rw [e.symm_apply_apply]; change _ = (b.symm (b _)).val; rw [b.symm_apply_apply]; rfl
  have H := congrArg Matrix.det m
  rw [Matrix.det_permute] at H
  change (τ.toRingHom.mapMatrix V).det = _ at H; rw [← τ.toRingHom.map_det] at H
  change τ V.det = _ at H; rw [fixed] at H
  have nz : V.det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr
      (fun i j h ↦ e.symm.injective (b.symm.injective (Subtype.ext h)))
  have unit : Perm.sign ρ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign ρ) with h | h
    · exact h
    rw [h] at H; norm_num at H; exact (nz (by linear_combination H / 2)).elim
  apply Perm.mem_alternatingGroup.mpr; simpa only [ρ, Equiv.Perm.sign_permCongr] using unit

private lemma data11 :
    (firstQ (X : (ZMod 11)[X])) = (X - 5) * (X ^ 3 + 5 * X ^ 2 + 3 * X - 5) ∧
      (secondQ (X : (ZMod 11)[X])) = (X ^ 2 + 3 * X - 5) * (X ^ 2 - 3 * X + 3) ∧
        Irreducible (X ^ 3 + 5 * X ^ 2 + 3 * X - 5 : (ZMod 11)[X]) ∧
          Irreducible (X ^ 2 + 3 * X - 5 : (ZMod 11)[X]) ∧
            Irreducible (X ^ 2 - 3 * X + 3 : (ZMod 11)[X]) := by
  let elevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩;
  have ch : (11 : (ZMod 11)[X]) = 0 := CharP.cast_eq_zero _ 11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [firstQ]; linear_combination (2 * X ^ 2 + 4 * X + 1) * ch
  · dsimp [secondQ]; linear_combination (X ^ 2 + 8) * ch
  all_goals apply irreducible_of_degree_le_three_of_not_isRoot
  all_goals
    first
    |
      (rw [show (X ^ 3 + 5 * X ^ 2 + 3 * X - 5 : (ZMod 11)[X]).natDegree = 3 by
            compute_degree!];
        decide)
    | (rw [show (X ^ 2 + 3 * X - 5 : (ZMod 11)[X]).natDegree = 2 by compute_degree!]; decide)
    | (rw [show (X ^ 2 - 3 * X + 3 : (ZMod 11)[X]).natDegree = 2 by compute_degree!]; decide)
    | intro z; simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat, eval_mul];
      revert z; decide +kernel

private lemma firstIrr : Irreducible (firstQ (X : ℚ[X])) := by
  let P := firstQ (X : ℤ[X]); have M : P.Monic := by dsimp [P, firstQ]; monicity!
  have deg : P.natDegree = 4 := by dsimp [P, firstQ]; compute_degree!
  suffices I : Irreducible P by
    simpa [P, firstQ] using (M.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp I
  apply (M.irreducible_iff_lt_natDegree_lt (fun h ↦ by simp [h] at deg)).mpr;
  intro g m D ⟨h, H⟩
  let p11 : Fact (Nat.Prime 11) := ⟨by decide⟩; let p17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [Finset.mem_Ioc, deg] at D; let j := Int.castRingHom (ZMod 11);
  let k := Int.castRingHom (ZMod 17)
  let A : (ZMod 11)[X] := X ^ 3 + 5 * X ^ 2 + 3 * X - 5
  have am : h.Monic := m.of_mul_monic_left (H ▸ M)
  have dv : A ∣ g.map j * h.map j := by
    rw [← Polynomial.map_mul, ← H];
    simp only [P, firstQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat];
    change A ∣ firstQ X; rw [data11.1]; exact dvd_mul_left ..
  have da : A.natDegree = 3 := by dsimp [A]; compute_degree!
  have id := natDegree_mul m.ne_zero am.ne_zero; rw [← H, deg] at id
  have d : g.natDegree = 1 := by
    rcases data11.2.2.1.prime.dvd_mul.mp dv with t | t <;>
            [have le := natDegree_le_of_dvd t (m.map j).ne_zero;
            have le := natDegree_le_of_dvd t (am.map j).ne_zero] <;>
          change A.natDegree ≤ _ at le <;>
        rw [da] at le <;>
      first
      | rw [m.natDegree_map] at le; omega
      | rw [am.natDegree_map] at le; omega
  obtain ⟨z, Z⟩ := exists_root_of_natDegree_eq_one ((m.natDegree_map k).trans d)
  have root := Z.dvd (map_dvd k (show g ∣ P from ⟨h, H⟩));
  apply (by decide : ∀ x : ZMod 17, firstQ x ≠ 0) z
  simpa [P, firstQ, IsRoot, map_ofNat] using root

private lemma residueOrder {F : ℤ[X]} (hm : F.Monic)
    (sep : (F.map (Int.castRingHom ℚ)).Separable) (p : ℕ) [Fact p.Prime] :
    let L := (F.map (Int.castRingHom ℚ)).SplittingField
    letI _residualNumberField : NumberField L :=
      { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    ∃ (Q : Ideal (𝓞 L)) (σ : (F.map (Int.castRingHom ℚ)).Gal),
      Q.IsMaximal ∧
        Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
          IsArithFrobAt ℤ σ Q ∧
            ∀ g : (ZMod p)[X],
              Irreducible g →
                g ∣ F.map (Int.castRingHom (ZMod p)) → g.natDegree ∣ orderOf σ := by
  classical
  let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; let := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let := mQ; let := lies; let := mQ.isPrime; let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field P
  let T := (𝓞 L) ⧸ Q; let B := ℤ ⧸ P
  have equiv := Int.quotientSpanNatEquivZMod p
  let := Fintype.ofEquiv (ZMod p) equiv.symm.toEquiv
  have cardB : Fintype.card B = p := by rw [Fintype.card_congr equiv.toEquiv, ZMod.card]
  have qnz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap (Q.over_def P).le
    intro h; rw [h] at hp; simp [P, Ideal.map_span, NeZero.ne p] at hp
  let := Fintype.ofFinite T
  let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T
  obtain ⟨a, ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  have fr : IsArithFrobAt ℤ a.val Q := by
    intro x; apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.mk Q (a • x) = Ideal.Quotient.mk Q (x ^ Nat.card (ℤ ⧸ Q.under ℤ))
    rw [← Ideal.Quotient.stabilizerHom_apply Q P G a x, ha,
      FiniteField.frobeniusAlgEquivOfAlgebraic_apply, map_pow, ← Q.over_def P,
      Nat.card_eq_fintype_card]
  refine ⟨Q, a.val, mQ, lies, fr, ?_⟩
  let z : ZMod p →+* T := (algebraMap B T).comp equiv.symm.toRingHom
  let : Algebra (ZMod p) T := z.toAlgebra
  have spL : ((F.map (algebraMap ℤ (𝓞 L))).map (algebraMap (𝓞 L) L)).Splits := by
    convert SplittingField.splits f using 1
    simp only [f, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; congr 1
  have spO :=
    spL.of_splits_algebraMap
      (by
        intro x hx; refine ⟨⟨x, F, hm, ?_⟩, rfl⟩
        have H := aeval_eq_zero_of_mem_rootSet hx
        simp only [aeval_def, eval₂_map] at H ⊢
        convert H using 2; exact Subsingleton.elim _ _)
  have red : ((F.map (Int.castRingHom (ZMod p))).map z).Splits := by
    convert spO.map (Ideal.Quotient.mk Q) using 1; simp only [Polynomial.map_map]; congr 1
    exact Subsingleton.elim _ _
  intro g irr dvd
  have sp := red.of_dvd (map_ne_zero (hm.map _).ne_zero) (map_dvd z dvd)
  have d := irr.natDegree_dvd_finrank (L := T) sp
  have Bdim : finrank (ZMod p) T = finrank B T := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    calc
      p ^ finrank (ZMod p) T = Fintype.card T := by
        simpa using (Module.card_eq_pow_finrank (K := ZMod p) (V := T)).symm
      _ = p ^ finrank B T := by
        simpa only [cardB] using (Module.card_eq_pow_finrank (K := B) (V := T))
  have r := orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) a
  rw [ha, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at r
  exact (Bdim ▸ d).trans (r.trans (dvd_of_eq (Subgroup.orderOf_coe a).symm))

private lemma sizeFirst :
    finrank ℚ (firstQ (X : ℚ[X])).SplittingField = 12 ∧
      Nonempty ((firstQ (X : ℚ[X])).Gal ≃* alternatingGroup (Fin 4)) := by
  classical
  let f := firstQ (X : ℚ[X]); let L := f.SplittingField;
  let iso : IsGalois ℚ L := IsGalois.of_separable_splitting_field firstIrr.separable
  let split : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have deg : f.natDegree = 4 := by dsimp [f, firstQ]; compute_degree!
  have n : Fintype.card (f.rootSet ℂ) = 4 :=
    (card_rootSet_eq_natDegree firstIrr.separable (IsAlgClosed.splits _)).trans deg
  let h := Gal.galActionHom f ℂ; let G := h.range
  have ev := evenImage (f := f) rfl n
  have cnt : Nat.card G = finrank ℚ L := by
    rw [← IsGalois.card_aut_eq_finrank];
    exact Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f ℂ)).symm.toEquiv
  have four : 4 ∣ finrank ℚ L := by
    rw [← deg];
    exact firstIrr.natDegree_dvd_finrank (SplittingField.splits f)
  have three : 3 ∣ finrank ℚ L := by
    let M := firstQ (X : ℤ[X]); let j := Int.castRingHom ℚ;
    let k := Int.castRingHom (ZMod 11); let p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
    have eq : M.map j = f := by simp [M, j, f, firstQ]
    obtain ⟨_, σ, _, _, _, S⟩ :=
      residueOrder (F := M) (by dsimp [M, firstQ]; monicity!) (eq ▸ firstIrr.separable) 11
    let A : (ZMod 11)[X] := X ^ 3 + 5 * X ^ 2 + 3 * X - 5
    have dv : A ∣ M.map k := by
      simp only [M, firstQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat];
      change A ∣ firstQ X; rw [data11.1]; exact dvd_mul_left ..
    have da : A.natDegree = 3 := by dsimp [A]; compute_degree!
    have T := (S A data11.2.2.1 dv).trans (orderOf_dvd_natCard σ)
    rw [da, eq] at T; exact T.trans (dvd_of_eq (IsGalois.card_aut_eq_finrank ℚ L))
  have nt : Nontrivial (f.rootSet ℂ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have cntA : Nat.card (alternatingGroup (f.rootSet ℂ)) = 12 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, n]; decide
  have le := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective ev)
  change Nat.card G ≤ Nat.card (alternatingGroup (f.rootSet ℂ)) at le
  rw [cnt, cntA] at le; have pos := Module.finrank_pos (R := ℚ) (M := L);
  have dim : finrank ℚ L = 12 := by omega
  have same : G = alternatingGroup (f.rootSet ℂ) :=
    Subgroup.eq_of_le_of_card_ge ev (by rw [cnt, cntA, dim])
  let e := Fintype.equivFinOfCardEq n;
  let eG := MonoidHom.ofInjective (Gal.galActionHom_injective f ℂ)
  exact ⟨dim, ⟨eG.trans ((MulEquiv.subgroupCongr same).trans e.altCongrHom)⟩⟩

private abbrev theta {S : Type*} [Field S] (x y : S) :=
  (3 * x + 4 * y + x * y) / 2

private lemma coord {S : Type*} [Field S] [CharZero S] (x y : S) (A : x ^ 2 = 2)
    (B : y ^ 2 = -1) :
    let t := theta x y
    secondQ t = 0 ∧
      85 * x = -54 + 27 * t - 2 * t ^ 2 - 3 * t ^ 3 ∧
        119 * y = 72 + 32 * t - 3 * t ^ 2 + 4 * t ^ 3 := by
  intro t; dsimp only [secondQ, theta, t]; refine ⟨?_, ?_, ?_⟩
  · linear_combination
      (x ^ 2 * (y ^ 4 / 16 + 3 * y ^ 3 / 4 + 27 * y ^ 2 / 8 + 27 * y / 4 + 81 / 16) +
                      x * (y ^ 4 + 9 * y ^ 3 + 27 * y ^ 2 + 27 * y) +
                    49 * y ^ 4 / 8 +
                  75 * y ^ 3 / 2 +
                243 * y ^ 2 / 4 +
              27 * y / 2 +
            81 / 8) *
          A +
        (36 * x + y ^ 2 * (18 * x + 113 / 4) + y * (66 * x + 75) + 373 / 4) * B
  · linear_combination
      (x * (3 * y ^ 3 / 8 + 27 * y ^ 2 / 8 + 81 * y / 8 + 81 / 8) + 9 * y ^ 3 / 2 +
                55 * y ^ 2 / 2 +
              87 * y / 2 +
            9 / 2) *
          A +
        (259 * x / 4 + y * (75 * x / 4 + 33) + 63) * B
  · linear_combination
      (x * (-y ^ 3 / 2 - 9 * y ^ 2 / 2 - 27 * y / 2 - 27 / 2) - 6 * y ^ 3 - 141 * y ^ 2 / 4 -
              99 * y / 2 +
            27 / 4) *
          A +
        (-75 * x + y * (-25 * x - 44) - 117 / 2) * B

open IntermediateField
private lemma secondField :
    let r : ℂ := (Real.sqrt 2 : ℝ);
    let K := ℚ⟮r, Complex.I⟯;
    let t := theta r Complex.I
    secondQ t = 0 ∧
      ℚ⟮t⟯ = K ∧
        IsSplittingField ℚ K (secondQ X) ∧
          Irreducible (secondQ (X : ℚ[X])) ∧ finrank ℚ K = 4 ∧ ∀ σ : K ≃ₐ[ℚ] K, σ ^ 2 = 1 := by
  intro r K t
  have R : r ^ 2 = 2 := by
    change ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2;
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have cp := coord r Complex.I R Complex.I_sq
  let x : K := ⟨r, subset_adjoin ℚ _ (by simp)⟩;
  let i : K := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
  have X : x ^ 2 = 2 := Subtype.ext R; have I : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  let H := ℚ⟮r⟯;
  have jr : IsIntegral ℚ r :=
    ⟨Polynomial.X ^ 2 - 2, by monicity!, by simp [R]⟩
  have minR : minpoly ℚ r = Polynomial.X ^ 2 - 2 := by
    symm; apply minpoly.eq_of_irreducible_of_monic _ (by simp [R, map_ofNat]) (by monicity!)
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (Polynomial.X ^ 2 - 2 : ℚ[X]).natDegree = 2 by compute_degree!]; decide
    · intro z H; apply (by norm_num : ¬IsSquare (2 : ℚ)); use z;
      change eval z (Polynomial.X ^ 2 - 2) = 0 at H
      simp only [eval_sub, eval_X, eval_pow, eval_ofNat] at H; linear_combination -H
  have degH : finrank ℚ H = 2 := by rw [adjoin.finrank jr, minR]; compute_degree!
  have allReal : H ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
    adjoin_simple_le_iff.mpr ⟨Real.sqrt 2, rfl⟩
  have ns (z : H) : z ^ 2 ≠ -1 := by
    intro Z; obtain ⟨a, A⟩ := allReal z.property; change (a : ℂ) = (z : ℂ) at A;
    have V := congrArg Subtype.val Z; change (z : ℂ) ^ 2 = -1 at V; rw [← A] at V
    have E : a ^ 2 = -1 := by exact_mod_cast V
    nlinarith [sq_nonneg a]
  let P : H[X] := Polynomial.X ^ 2 + 1
  have irr : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show P.natDegree = 2 by dsimp [P]; compute_degree!]; decide
    · intro z h; apply ns z; change eval z P = 0 at h; simp [P] at h; linear_combination h
  have ann : aeval Complex.I P = 0 := by simp [P, Complex.I_sq]
  have J : IsIntegral H Complex.I := ⟨P, by dsimp [P]; monicity!, ann⟩
  have mq := minpoly.eq_of_irreducible_of_monic irr ann (show P.Monic by dsimp [P]; monicity!)
  have dj : finrank H H⟮Complex.I⟯ = 2 := by
    rw [adjoin.finrank J, ← mq]; dsimp [P];
    compute_degree!
  have E : H⟮Complex.I⟯.restrictScalars ℚ = K := adjoin_simple_adjoin_simple ..
  have deg : finrank ℚ K = 4 := by
    rw [← E]; change finrank ℚ H⟮Complex.I⟯ = 4;
    rw [← finrank_mul_finrank ℚ H H⟮Complex.I⟯, degH, dj]
  have tn : t ∈ K := by
    change (3 * r + 4 * Complex.I + r * Complex.I) / 2 ∈ K;
    have a := x.property; have b := i.property; change r ∈ K at a; change Complex.I ∈ K at b;
    exact
      div_mem
        (add_mem (add_mem (mul_mem (K.natCast_mem 3) a) (mul_mem (K.natCast_mem 4) b))
          (mul_mem a b))
        (K.natCast_mem 2)
  have top : ℚ⟮t⟯ = K := by
    apply le_antisymm (adjoin_simple_le_iff.mpr tn) (adjoin_le_iff.mpr ?_); let V := ℚ⟮t⟯;
    let z := AdjoinSimple.gen ℚ t
    have a : r ∈ V := by
      let e : V := (-54 + 27 * z - 2 * z ^ 2 - 3 * z ^ 3) / 85;
      have eq : (e : ℂ) = r := by
        change ((-54 + 27 * t - 2 * t ^ 2 - 3 * t ^ 3) : ℂ) / 85 = r;
        linear_combination -cp.2.1 / 85
      exact eq ▸ e.property
    have b : Complex.I ∈ V := by
      let e : V := (72 + 32 * z - 3 * z ^ 2 + 4 * z ^ 3) / 119;
      have eq : (e : ℂ) = Complex.I := by
        change ((72 + 32 * t - 3 * t ^ 2 + 4 * t ^ 3) : ℂ) / 119 = Complex.I;
        linear_combination -cp.2.2 / 119
      exact eq ▸ e.property
    rintro u (rfl | h)
    · exact a
    · obtain rfl := Set.mem_singleton_iff.mp h; exact b
  have M : (secondQ (Polynomial.X : ℚ[X])).Monic := by dsimp [secondQ]; monicity!
  have A : aeval t (secondQ (Polynomial.X : ℚ[X])) = 0 := by
    simpa only [secondQ, map_add, map_pow, map_mul, map_ofNat, aeval_X] using cp.1
  have integral : IsIntegral ℚ t := ⟨_, M, A⟩
  have min :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic integral) M (minpoly.dvd ℚ t A)
      (by rw [← adjoin.finrank integral, top, deg]; dsimp [secondQ]; compute_degree)
  have Irr : Irreducible (secondQ (Polynomial.X : ℚ[X])) := min ▸ minpoly.irreducible integral
  have split : IsSplittingField ℚ K (secondQ Polynomial.X) := by
    constructor
    · have fac :
        (secondQ (Polynomial.X : ℚ[X])).map (algebraMap ℚ K) =
          (Polynomial.X - C (theta x i)) * (Polynomial.X - C (theta x (-i))) *
              (Polynomial.X - C (theta (-x) i)) *
            (Polynomial.X - C (theta (-x) (-i))) := by
        simp only [secondQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_ofNat]
        have a := congrArg (C : K →+* K[X]) X; have b := congrArg (C : K →+* K[X]) I
        simp only [map_pow, map_ofNat, map_neg, map_one] at a b
        have double (m n : K) :
          (2 : K[X]) * (Polynomial.X - C (theta m n)) =
            2 * Polynomial.X - (3 * C m + 4 * C n + C m * C n) := by
          have H :=
            congrArg (C : K →+* K[X])
              (show 2 * theta m n = 3 * m + 4 * n + m * n by dsimp [theta]; ring);
          simp only [map_mul, map_ofNat, map_add] at H; linear_combination -H
        apply mul_left_cancel₀ (by norm_num : (16 : K[X]) ≠ 0)
        calc
          _ =
              (2 * Polynomial.X - (3 * C x + 4 * C i + C x * C i)) *
                    (2 * Polynomial.X - (3 * C x + 4 * C (-i) + C x * C (-i))) *
                  (2 * Polynomial.X - (3 * C (-x) + 4 * C i + C (-x) * C i)) *
                (2 * Polynomial.X - (3 * C (-x) + 4 * C (-i) + C (-x) * C (-i))) :=
            by
            simp only [map_neg];
            linear_combination
              (8 * Polynomial.X ^ 2 * (C i) ^ 2 + 72 * Polynomial.X ^ 2 +
                            192 * Polynomial.X * (C i) ^ 2 +
                          (C x) ^ 2 * (-(C i) ^ 4 + 18 * (C i) ^ 2 - 81) +
                        30 * (C i) ^ 4 +
                      324 * (C i) ^ 2 -
                    162) *
                  a +
                (144 * Polynomial.X ^ 2 + 384 * Polynomial.X - 196 * (C i) ^ 2 + 844) * b
          _ = _ := by rw [← double, ← double, ← double, ← double]; ring
      rw [fac];
      exact
        ((Splits.X_sub_C _).mul (Splits.X_sub_C _) |>.mul (Splits.X_sub_C _)).mul
          (Splits.X_sub_C _)
    · let z : K := ⟨t, tn⟩;
      have root : z ∈ (secondQ (Polynomial.X : ℚ[X])).rootSet K := by
        rw [mem_rootSet_of_ne M.ne_zero];
        simp only [secondQ, map_add, map_mul, map_pow, map_ofNat, aeval_X]; apply Subtype.ext;
        exact cp.1
      let J := adjoin ℚ ((secondQ (Polynomial.X : ℚ[X])).rootSet K);
      have Z : z ∈ J := subset_adjoin _ _ root
      have full : J = ⊤ := by
        apply top_unique; intro a _
        have inc : K ≤ J.map K.val := le_trans top.ge (adjoin_simple_le_iff.mpr ⟨z, Z, rfl⟩)
        obtain ⟨w, W, eq⟩ := inc a.property; exact (Subtype.ext eq : w = a) ▸ W
      rw [←
        adjoin_toSubalgebra_of_isAlgebraic
          (fun y hy ↦
            (show IsIntegral ℚ _ from ⟨_, M, aeval_eq_zero_of_mem_rootSet hy⟩).isAlgebraic)];
      change J.toSubalgebra = ⊤; rw [full]; rfl
  refine ⟨cp.1, top, split, Irr, deg, ?_⟩; intro σ
  have flip (a : K) (h : σ (a ^ 2) = a ^ 2) : (σ ^ 2) a = a := by
    rw [map_pow] at h;
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with E | E <;> change σ (σ a) = a <;> rw [E] <;>
      simp [E]
  have A := flip x (by rw [X, map_ofNat]); have B := flip i (by rw [I, map_neg, map_one])
  let S := (σ ^ 2).toAlgHom.equalizer (AlgHom.id ℚ K);
  have p : ℚ⟮x, i⟯ = ⊤ := by
    let H := ℚ⟮x, i⟯;
    have T : K ≤ H.map K.val :=
      adjoin_le_iff.mpr
        (by
          rintro z (rfl | h)
          · exact ⟨x, subset_adjoin ℚ _ (by simp), rfl⟩
          · obtain rfl := Set.mem_singleton_iff.mp h;
            exact ⟨i, subset_adjoin ℚ _ (by simp), rfl⟩)
    apply top_unique; intro z _; obtain ⟨b, B, h⟩ := T z.property;
    exact (Subtype.ext h : b = z) ▸ B
  let finK : FiniteDimensional ℚ K := finite_of_finrank_pos (deg ▸ (by decide : 0 < 4))
  have inc : Algebra.adjoin ℚ ({ x, i } : Set K) ≤ S :=
    Algebra.adjoin_le
      (by
        rintro z (rfl | h)
        · exact A
        · obtain rfl := Set.mem_singleton_iff.mp h; exact B)
  rw [← adjoin_toSubalgebra_of_isAlgebraic (fun z _ ↦ (IsIntegral.of_finite ℚ z).isAlgebraic),
    p] at inc
  apply AlgEquiv.ext; intro z; exact inc (show z ∈ (⊤ : Subalgebra ℚ K) from trivial)

private lemma ontoProduct {G U V : Type*} [Group G] [Group U] [Group V] (a : G →* U)
    (b : G →* V) (A : Function.Surjective a) (B : Function.Surjective b)
    (e : U ≃* alternatingGroup (Fin 4)) (two : ∀ v : V, v ^ 2 = 1) :
    Function.Surjective (a.prod b) := by
  have first (u : U) : ∃ g : G, a g = u ∧ b g = 1 := by
    obtain ⟨c, d, eq⟩ :=
      (by decide +kernel : ∀ t : alternatingGroup (Fin 4), ∃ c d, t = c ^ 2 * d ^ 2) (e u)
    obtain ⟨g, H⟩ := A (e.symm c); obtain ⟨h, J⟩ := A (e.symm d)
    use g ^ 2 * h ^ 2; constructor
    · apply e.injective; simp [map_pow, H, J, eq]
    · simp [map_pow, two]
  rintro ⟨u, v⟩; obtain ⟨x, X⟩ := B v; obtain ⟨y, Y, Z⟩ := first (u * (a x)⁻¹);
  exact
    ⟨y * x,
      Prod.ext (by change a (y * x) = _; simp [Y]) (by change b (y * x) = _; simp [X, Z])⟩

private lemma composite (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A]
    [FiniteDimensional ℚ B] [Normal ℚ A] [Normal ℚ B] (dA : finrank ℚ A = 12)
    (dB : finrank ℚ B = 4) (e : (A ≃ₐ[ℚ] A) ≃* alternatingGroup (Fin 4))
    (two : ∀ σ : B ≃ₐ[ℚ] B, σ ^ 2 = 1) :
    A ⊓ B = ⊥ ∧
      finrank ℚ (A ⊔ B : IntermediateField ℚ ℂ) = 48 ∧
        Function.Bijective (restrictNormalHomSupProd A B) := by
  classical
  let L := A ⊔ B;
  let algA : Algebra A L := (inclusion (show A ≤ L from le_sup_left)).toAlgebra;
  let algB : Algebra B L := (inclusion (show B ≤ L from le_sup_right)).toAlgebra
  let ga : IsGalois ℚ A := { }; let gb : IsGalois ℚ B := { }; let gl : IsGalois ℚ L := { }
  let a := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := L) A;
  let b := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := L) B
  have sur :=
    ontoProduct a b (AlgEquiv.restrictNormalHom_surjective L)
      (AlgEquiv.restrictNormalHom_surjective L) e two
  have bij : Function.Bijective (restrictNormalHomSupProd A B) :=
    ⟨restrictNormalHomSupProd_injective A B, sur⟩
  have n := Nat.card_congr (Equiv.ofBijective _ bij);
  rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank, dA, dB] at n
  refine ⟨le_antisymm ?_ bot_le, n, bij⟩; intro z ⟨A', B'⟩; let x : A := ⟨z, A'⟩;
  let y : B := ⟨z, B'⟩
  have fixed (σ : A ≃ₐ[ℚ] A) : σ x = x := by
    obtain ⟨τ, H⟩ := sur (σ, 1); have l : a τ = σ := congrArg Prod.fst H;
    have r : b τ = 1 := congrArg Prod.snd H
    have lx := τ.restrictNormal_commutes A x; have ry := τ.restrictNormal_commutes B y
    change algebraMap A L (a τ x) = τ (algebraMap A L x) at lx;
    change algebraMap B L (b τ y) = τ (algebraMap B L y) at ry; rw [l] at lx; rw [r] at ry
    apply (algebraMap A L).injective; exact lx.trans ry.symm
  obtain ⟨c, C⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr fixed)
  exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val C⟩

open Classical in
/-- **The two quartics with linear coefficient twenty-four have disjoint splitting fields.**
The groups of $X⁴+24X+36$ and $X⁴+24X+73$ are the alternating group on four letters and
the Klein four group, respectively. The second field is $ℚ(√2,i)$, generated by the root
$(3√2+4i+i√2)/2$. The two splitting fields intersect in $ℚ$, and restriction identifies
the group of their degree-48 compositum with the product. At 11 their irreducible factor
degrees are $(1,3)$ and $(2,2)$, respectively.

Source: the two individual group computations are posed as an exercise in K. Conrad,
[*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
after Remark 4.4, p. 13. The solution, disjointness and the prime check are derived here. -/
public theorem
  the_disjoint_splitting_fields_of_the_two_quartics_with_linear_coefficient_twenty_four :
    let f : ℚ[X] := Polynomial.X ^ 4 + 24 * Polynomial.X + 36;
    let g : ℚ[X] := Polynomial.X ^ 4 + 24 * Polynomial.X + 73
    let A := adjoin ℚ (f.rootSet ℂ);
    let B := adjoin ℚ (g.rootSet ℂ);
    let r : ℂ := (Real.sqrt 2 : ℝ)
    let t := (3 * r + 4 * Complex.I + r * Complex.I) / 2
    Irreducible f ∧
      Irreducible g ∧
        g.eval₂ (algebraMap ℚ ℂ) t = 0 ∧
          B = ℚ⟮r, Complex.I⟯ ∧
            ℚ⟮t⟯ = B ∧
              Nonempty ((A ≃ₐ[ℚ] A) ≃* alternatingGroup (Fin 4)) ∧
                finrank ℚ B = 4 ∧
                  (∀ σ : B ≃ₐ[ℚ] B, σ ^ 2 = 1) ∧
                    A ⊓ B = ⊥ ∧
                      finrank ℚ (A ⊔ B : IntermediateField ℚ ℂ) = 48 ∧
                        (∃ e : (↥(A ⊔ B) ≃ₐ[ℚ] ↥(A ⊔ B)) ≃* (A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B),
                            ∀ (σ) (x : A) (y : B),
                              ((e σ).1 x : ℂ) = ((σ (inclusion le_sup_left x)) : ℂ) ∧
                                ((e σ).2 y : ℂ) = ((σ (inclusion le_sup_right y)) : ℂ)) ∧
                          let X := (Polynomial.X : (ZMod 11)[X]);
                          X ^ 4 + 24 * X + 36 = (X - 5) * (X ^ 3 + 5 * X ^ 2 + 3 * X - 5) ∧
                            X ^ 4 + 24 * X + 73 = (X ^ 2 + 3 * X - 5) * (X ^ 2 - 3 * X + 3) ∧
                              Irreducible (X ^ 3 + 5 * X ^ 2 + 3 * X - 5) ∧
                                Irreducible (X ^ 2 + 3 * X - 5) ∧
                                  Irreducible (X ^ 2 - 3 * X + 3) := by
  classical
  intro f g A B r t
  obtain ⟨root, gen, spl, I, dB, squares⟩ := secondField
  let firstSplit : IsSplittingField ℚ A f :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let secondSplit : IsSplittingField ℚ B g :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let firstFinite := IsSplittingField.finiteDimensional A f;
  let secondFinite := IsSplittingField.finiteDimensional B g
  let normA := Normal.of_isSplittingField f (E := A);
  let normB := Normal.of_isSplittingField g (E := B)
  have eq : B = ℚ⟮r, Complex.I⟯ := by
    let H := ℚ⟮r, Complex.I⟯; let other : IsSplittingField ℚ H g := spl
    have sub : B ≤ H := by
      change adjoin ℚ _ ≤ _; apply adjoin_le_iff.mpr; intro z Z
      have E := aeval_eq_zero_of_mem_rootSet Z
      have e : ((g.map (algebraMap ℚ H)).map (algebraMap H ℂ)).IsRoot z := by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; rw [IsRoot, eval_map]; exact E
      obtain ⟨a, A⟩ :=
        (IsSplittingField.splits H g).mem_range_of_isRoot (map_ne_zero I.ne_zero) e
      exact A ▸ a.property
    have mem : t ∈ B :=
      subset_adjoin ℚ _
        ((mem_rootSet_of_ne I.ne_zero).mpr
          (by simpa [g, secondQ, t, theta, map_ofNat] using root))
    exact le_antisymm sub (gen ▸ adjoin_simple_le_iff.mpr mem)
  have e := IsSplittingField.algEquiv A f
  obtain ⟨dA, ⟨u⟩⟩ := sizeFirst
  let left := e.autCongr.trans u
  have degA := e.toLinearEquiv.finrank_eq.trans dA
  have sq (σ : B ≃ₐ[ℚ] B) : σ ^ 2 = 1 := by revert σ; rw [eq]; exact squares
  have degB : finrank ℚ B = 4 := eq ▸ dB
  obtain ⟨meet, dd, bij⟩ := composite A B degA degB left sq
  refine
    ⟨firstIrr, I, ?_, eq, gen.trans eq.symm, ⟨left⟩, degB, sq, meet, dd,
      ⟨MulEquiv.ofBijective _ bij, ?_⟩, data11⟩
  · change g.aeval t = 0;
    simpa only [g, secondQ, map_add, map_pow, map_mul, map_ofNat, aeval_X] using root
  · intro σ x y; let L := A ⊔ B;
    let a : Algebra A L := (inclusion (show A ≤ L from le_sup_left)).toAlgebra;
    let b : Algebra B L := (inclusion (show B ≤ L from le_sup_right)).toAlgebra
    exact
      ⟨congrArg Subtype.val (σ.restrictNormal_commutes A x),
        congrArg Subtype.val (σ.restrictNormal_commutes B y)⟩

open Classical in
/-- **The simultaneous Frobenius at eleven has order six.**
For the product of $X⁴+24X+36$ and $X⁴+24X+73$, there is a prime above eleven at which
an arithmetic Frobenius in the splitting field has order exactly six. Its order is divisible
by the degrees three and two in the respective factorizations; the product group has exponent six.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
exercise after Remark 4.4, p. 13. The joint Frobenius computation is derived here. -/
public theorem order_six_frobenius_above_eleven_for_the_two_quartics :
    let F :=
      ((Polynomial.X ^ 4 + 24 * Polynomial.X + 36) *
          (Polynomial.X ^ 4 + 24 * Polynomial.X + 73) :
        ℤ[X]);
    let f := F.map (Int.castRingHom ℚ)
    letI _jointNumberField : NumberField f.SplittingField :=
      { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    ∃ (Q : Ideal (𝓞 f.SplittingField)) (σ : f.Gal),
      Q.IsMaximal ∧
        Q.LiesOver (Ideal.span {(11 : ℤ)}) ∧ IsArithFrobAt ℤ σ Q ∧ orderOf σ = 6 := by
  classical
  let F := firstQ (Polynomial.X : ℤ[X]) * secondQ Polynomial.X;
  let f := F.map (Int.castRingHom ℚ)
  let nf : NumberField f.SplittingField :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let elevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P := firstQ (Polynomial.X : ℚ[X]); let R := secondQ (Polynomial.X : ℚ[X]);
  have eq : f = P * R := by simp [P, R, f, F, firstQ, secondQ]
  obtain ⟨_, ⟨e⟩⟩ := sizeFirst
  obtain ⟨_, _, spl, irr, _, two⟩ := secondField
  let B := ℚ⟮((Real.sqrt 2 : ℝ) : ℂ), Complex.I⟯; let bSpl : IsSplittingField ℚ B R := spl
  let right := (IsSplittingField.algEquiv B R).autCongr
  have ex (σ : (P * R).Gal) : σ ^ 6 = 1 := by
    let h := Gal.restrictProd P R; apply Gal.restrictProd_injective P R;
    change h (σ ^ 6) = h 1; rw [map_pow, map_one]; apply Prod.ext
    · change (h σ).1 ^ 6 = 1; apply e.injective; rw [map_pow, map_one];
      exact (by decide +kernel : ∀ u : alternatingGroup (Fin 4), u ^ 6 = 1) _
    · have bound (g : B ≃ₐ[ℚ] B) : g ^ 6 = 1 := by
        rw [show 6 = 2 * 3 by decide, pow_mul, two g, one_pow]
      obtain ⟨g, G⟩ := right.surjective (h σ).2
      have E := congrArg right (bound g); change right (g ^ 6) = right 1 at E;
      rw [map_pow, map_one] at E; change (right g) ^ 6 = 1 at E
      change ((h σ).2) ^ 6 = 1; exact (congrArg (fun x : R.Gal ↦ x ^ 6) G).symm.trans E
  have sep : f.Separable := by
    rw [eq]; apply firstIrr.separable.mul irr.separable;
    apply firstIrr.coprime_iff_not_dvd.mpr; intro d
    have E :=
      eq_of_monic_of_dvd_of_natDegree_le (p := P) (q := R) (by dsimp [P, firstQ]; monicity!)
        (by dsimp [R, secondQ]; monicity!) d
        (by
          rw [show P.natDegree = 4 by dsimp [P, firstQ]; compute_degree!];
          dsimp [R, secondQ]; compute_degree)
    have bad := congrArg (Polynomial.eval (0 : ℚ)) E; norm_num [P, R, firstQ, secondQ] at bad
  obtain ⟨Q, σ, m, l, frob, ord⟩ :=
    residueOrder (F := F) (by dsimp [F, firstQ, secondQ]; monicity!) sep 11
  have red :
    F.map (Int.castRingHom (ZMod 11)) =
      ((Polynomial.X - 5) *
          (Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 + 3 * Polynomial.X - 5)) *
        ((Polynomial.X ^ 2 + 3 * Polynomial.X - 5) *
          (Polynomial.X ^ 2 - 3 * Polynomial.X + 3)) :=
    by rw [← data11.1, ← data11.2.1]; simp [F, firstQ, secondQ]
  let c : (ZMod 11)[X] := Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 + 3 * Polynomial.X - 5;
  let b : (ZMod 11)[X] := Polynomial.X ^ 2 + 3 * Polynomial.X - 5
  have d3 :=
    ord c data11.2.2.1 (by rw [red]; exact (dvd_mul_left ..).trans (dvd_mul_right ..))
  have d2 :=
    ord b data11.2.2.2.1 (by rw [red]; exact (dvd_mul_right ..).trans (dvd_mul_left ..))
  rw [show c.natDegree = 3 by dsimp [c]; compute_degree!] at d3;
  rw [show b.natDegree = 2 by dsimp [b]; compute_degree!] at d2
  have cap : ∀ g : f.Gal, g ^ 6 = 1 := eq ▸ ex
  have up := Nat.le_of_dvd (by decide : 0 < 6) (orderOf_dvd_iff_pow_eq_one.mpr (cap σ));
  have pos := orderOf_pos σ
  exact ⟨Q, σ, m, l, frob, by omega⟩

end MetaMathlibExt
