/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The Fano-plane field of a symmetric septic -/

namespace MetaMathlibExt
namespace SepticPlaneField
open NumberField Module Polynomial
private noncomputable abbrev rat (F : ℤ[X]) :=
  F.map (Int.castRingHom ℚ)

private noncomputable abbrev modp (F : ℤ[X]) (p : ℕ) :=
  F.map (Int.castRingHom (ZMod p))

private noncomputable abbrev Rts (F : ℤ[X]) :=
  (rat F).rootSet (rat F).SplittingField

private noncomputable def act (F : ℤ[X]) : (rat F).Gal →* Equiv.Perm (Rts F) :=
  letI _permutationSplitFact :
    Fact (((rat F).map (algebraMap _ (rat F).SplittingField)).Splits) :=
    ⟨SplittingField.splits _⟩
  Gal.galActionHom _ _

private lemma specialize {F : ℤ[X]} (hm : F.Monic) (sep : (rat F).Separable) (p : ℕ)
    [Fact p.Prime] (good : (modp F p).Separable) {C : Prop}
    (useData :
      ∀ (T : Type) [Field T] [Fintype T] [Algebra (ZMod p) T],
        ((modp F p).map (algebraMap (ZMod p) T)).Splits →
          ∀ (σ : (rat F).Gal) (r : Rts F → T),
            Function.Injective r →
              (∀ y, y ∈ (modp F p).rootSet T → ∃ x, r x = y) →
                (∀ x, r x ∈ (modp F p).rootSet T) → (∀ x, r (act F σ x) = (r x) ^ p) → C) :
    C := by
  classical
  let f := rat F; let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let fs : Fact ((f.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits f⟩
  let : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; let := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let := mQ; let := lies; let := mQ.isPrime; let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field P
  let T := (𝓞 L) ⧸ Q; let B := ℤ ⧸ P
  let e := Int.quotientSpanNatEquivZMod p
  let := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have cardB : Fintype.card B = p := by rw [Fintype.card_congr e.toEquiv, ZMod.card]
  have qnz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap (Q.over_def P).le
    intro h; rw [h] at hp; simp [P, Ideal.map_span, NeZero.ne p] at hp
  let := Fintype.ofFinite T
  let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let τ :=
    FiniteField.frobeniusAlgEquivOfAlgebraic B
      T
  -- Lift the residue Frobenius through the decomposition group.
  obtain ⟨a, ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  let z : ZMod p →+* T := (algebraMap B T).comp e.symm.toRingHom
  let : Algebra (ZMod p) T := z.toAlgebra
  let fo := F.map (algebraMap ℤ (𝓞 L)); let m := Ideal.Quotient.mk Q
  have compat : fo.map m = (modp F p).map z := by
    simp only [fo, modp, map_map]; congr 1;
    exact Subsingleton.elim _ _
  have equivL : fo.map (algebraMap (𝓞 L) L) = f.map (algebraMap ℚ L) := by
    simp only [fo, f, rat, map_map]; congr 1
  have spL : (fo.map (algebraMap (𝓞 L) L)).Splits := equivL ▸ SplittingField.splits f
  have spO :=
    spL.of_splits_algebraMap
      (by
        intro x hx; refine ⟨⟨x, F, hm, ?_⟩, rfl⟩; have H := aeval_eq_zero_of_mem_rootSet hx
        simp only [fo, aeval_def, eval₂_map] at H ⊢; convert H using 2;
        exact Subsingleton.elim _ _)
  have red : ((modp F p).map z).Splits := compat ▸ spO.map m
  have intg (x : Rts F) : IsIntegral ℤ x.val := by
    refine ⟨F, hm, ?_⟩; have H := aeval_eq_zero_of_mem_rootSet x.prop
    simp only [rat, aeval_def, eval₂_map] at H ⊢; convert H using 2;
    exact Subsingleton.elim _ _
  let u (x : Rts F) : 𝓞 L := ⟨x.val, intg x⟩
  have inroot (x : Rts F) : u x ∈ fo.roots := by
    apply (mem_roots (hm.map _).ne_zero).mpr
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L); rw [map_zero]
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    change (fo.map (algebraMap (𝓞 L) L)).eval x.val = 0
    rw [equivL, eval_map];
    exact
      aeval_eq_zero_of_mem_rootSet
        x.2
  -- Separable reduction keeps the integral roots distinct.
  have mr := spO.roots_map_of_ne_zero (φ := m) ((hm.map _).map _).ne_zero
  have nod : (fo.roots.map m).Nodup := by rw [← mr, compat]; exact nodup_roots good.map
  have inj := (Multiset.nodup_map_iff_inj_on (nod.of_map m)).mp nod
  let r (x : Rts F) := m (u x)
  have ri : Function.Injective r := by
    intro x y eq
    exact Subtype.ext (congrArg (fun b : 𝓞 L => b.val) (inj _ (inroot x) _ (inroot y) eq))
  have memr (x : Rts F) : r x ∈ (modp F p).rootSet T := by
    rw [rootSet_def]; change r x ∈ (((modp F p).map z).roots.toFinset : Finset T)
    rw [Multiset.mem_toFinset, ← compat, mr]; exact Multiset.mem_map.mpr ⟨_, inroot x, rfl⟩
  let rr (x : Rts F) : (modp F p).rootSet T := ⟨r x, memr x⟩
  have onto : Function.Surjective rr := by
    refine ((Fintype.bijective_iff_injective_and_card rr).mpr ⟨?_, ?_⟩).2
    · exact fun _ _ eq => ri (congrArg Subtype.val eq)
    · change Fintype.card ((rat F).rootSet L) = Fintype.card ((modp F p).rootSet T)
      rw [card_rootSet_eq_natDegree good red,
        card_rootSet_eq_natDegree sep (SplittingField.splits _)]
      exact (hm.natDegree_map _).trans (hm.natDegree_map _).symm
  let σ := Gal.restrict f L a.val
  apply
    useData T red σ r ri
      (fun y hy => by obtain ⟨x, h⟩ := onto ⟨y, hy⟩; exact ⟨x, congrArg Subtype.val h⟩) memr
  intro x
  have cp : u (act F σ x) = a.val • u x := by
    apply Subtype.ext;
    exact Gal.galActionHom_restrict f L a.val x
  change m (u (act F σ x)) = _; rw [cp];
  have he := Ideal.Quotient.stabilizerHom_apply Q P G a (u x)
  rw [ha] at he;
  exact he.symm.trans (by change (r x) ^ (Fintype.card B) = (r x) ^ p; rw [cardB])

private lemma pow_action {α T : Type*} [Monoid T] {π : Equiv.Perm α} {r : α → T} {p : ℕ}
    (h : ∀ x, r (π x) = r x ^ p) (k : ℕ) (x : α) : r ((π ^ k) x) = r x ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ' π, Equiv.Perm.mul_apply, h, ih, ← pow_mul, pow_succ]

private abbrev Pt :=
  Fin 7

private abbrev Id :=
  Fin 30

private abbrev Edge :=
  Finset Pt

private abbrev Design :=
  Finset Edge

private def pats : Id → Design :=
  ![{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, { 1, 3, 5 }, { 1, 4, 6 }, { 2, 3, 6 }, { 2, 4, 5 }},
    {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, { 1, 3, 6 }, { 1, 4, 5 }, { 2, 3, 5 }, { 2, 4, 6 }},
    {{0, 1, 2}, {0, 3, 5}, {0, 4, 6}, { 1, 3, 4 }, { 1, 5, 6 }, { 2, 3, 6 }, { 2, 4, 5 }},
    {{0, 1, 2}, {0, 3, 5}, {0, 4, 6}, { 1, 3, 6 }, { 1, 4, 5 }, { 2, 3, 4 }, { 2, 5, 6 }},
    {{0, 1, 2}, {0, 3, 6}, {0, 4, 5}, { 1, 3, 4 }, { 1, 5, 6 }, { 2, 3, 5 }, { 2, 4, 6 }},
    {{0, 1, 2}, {0, 3, 6}, {0, 4, 5}, { 1, 3, 5 }, { 1, 4, 6 }, { 2, 3, 4 }, { 2, 5, 6 }},
    {{0, 1, 3}, {0, 2, 4}, {0, 5, 6}, { 1, 2, 5 }, { 1, 4, 6 }, { 2, 3, 6 }, { 3, 4, 5 }},
    {{0, 1, 3}, {0, 2, 4}, {0, 5, 6}, { 1, 2, 6 }, { 1, 4, 5 }, { 2, 3, 5 }, { 3, 4, 6 }},
    {{0, 1, 3}, {0, 2, 5}, {0, 4, 6}, { 1, 2, 4 }, { 1, 5, 6 }, { 2, 3, 6 }, { 3, 4, 5 }},
    {{0, 1, 3}, {0, 2, 5}, {0, 4, 6}, { 1, 2, 6 }, { 1, 4, 5 }, { 2, 3, 4 }, { 3, 5, 6 }},
    {{0, 1, 3}, {0, 2, 6}, {0, 4, 5}, { 1, 2, 4 }, { 1, 5, 6 }, { 2, 3, 5 }, { 3, 4, 6 }},
    {{0, 1, 3}, {0, 2, 6}, {0, 4, 5}, { 1, 2, 5 }, { 1, 4, 6 }, { 2, 3, 4 }, { 3, 5, 6 }},
    {{0, 1, 4}, {0, 2, 3}, {0, 5, 6}, { 1, 2, 5 }, { 1, 3, 6 }, { 2, 4, 6 }, { 3, 4, 5 }},
    {{0, 1, 4}, {0, 2, 3}, {0, 5, 6}, { 1, 2, 6 }, { 1, 3, 5 }, { 2, 4, 5 }, { 3, 4, 6 }},
    {{0, 1, 4}, {0, 2, 5}, {0, 3, 6}, { 1, 2, 3 }, { 1, 5, 6 }, { 2, 4, 6 }, { 3, 4, 5 }},
    {{0, 1, 4}, {0, 2, 5}, {0, 3, 6}, { 1, 2, 6 }, { 1, 3, 5 }, { 2, 3, 4 }, { 4, 5, 6 }},
    {{0, 1, 4}, {0, 2, 6}, {0, 3, 5}, { 1, 2, 3 }, { 1, 5, 6 }, { 2, 4, 5 }, { 3, 4, 6 }},
    {{0, 1, 4}, {0, 2, 6}, {0, 3, 5}, { 1, 2, 5 }, { 1, 3, 6 }, { 2, 3, 4 }, { 4, 5, 6 }},
    {{0, 1, 5}, {0, 2, 3}, {0, 4, 6}, { 1, 2, 4 }, { 1, 3, 6 }, { 2, 5, 6 }, { 3, 4, 5 }},
    {{0, 1, 5}, {0, 2, 3}, {0, 4, 6}, { 1, 2, 6 }, { 1, 3, 4 }, { 2, 4, 5 }, { 3, 5, 6 }},
    {{0, 1, 5}, {0, 2, 4}, {0, 3, 6}, { 1, 2, 3 }, { 1, 4, 6 }, { 2, 5, 6 }, { 3, 4, 5 }},
    {{0, 1, 5}, {0, 2, 4}, {0, 3, 6}, { 1, 2, 6 }, { 1, 3, 4 }, { 2, 3, 5 }, { 4, 5, 6 }},
    {{0, 1, 5}, {0, 2, 6}, {0, 3, 4}, { 1, 2, 3 }, { 1, 4, 6 }, { 2, 4, 5 }, { 3, 5, 6 }},
    {{0, 1, 5}, {0, 2, 6}, {0, 3, 4}, { 1, 2, 4 }, { 1, 3, 6 }, { 2, 3, 5 }, { 4, 5, 6 }},
    {{0, 1, 6}, {0, 2, 3}, {0, 4, 5}, { 1, 2, 4 }, { 1, 3, 5 }, { 2, 5, 6 }, { 3, 4, 6 }},
    {{0, 1, 6}, {0, 2, 3}, {0, 4, 5}, { 1, 2, 5 }, { 1, 3, 4 }, { 2, 4, 6 }, { 3, 5, 6 }},
    {{0, 1, 6}, {0, 2, 4}, {0, 3, 5}, { 1, 2, 3 }, { 1, 4, 5 }, { 2, 5, 6 }, { 3, 4, 6 }},
    {{0, 1, 6}, {0, 2, 4}, {0, 3, 5}, { 1, 2, 5 }, { 1, 3, 4 }, { 2, 3, 6 }, { 4, 5, 6 }},
    {{0, 1, 6}, {0, 2, 5}, {0, 3, 4}, { 1, 2, 3 }, { 1, 4, 5 }, { 2, 4, 6 }, { 3, 5, 6 }},
    {{0, 1, 6}, {0, 2, 5}, {0, 3, 4}, { 1, 2, 4 }, { 1, 3, 5 }, { 2, 3, 6 }, { 4, 5, 6 }}]

private noncomputable abbrev ZF (R : Type*) [CommRing R] : R[X] :=
  X ^ 7 - X - 1

private noncomputable abbrev f :=
  ZF ℚ

private noncomputable abbrev L : Type :=
  f.SplittingField

private noncomputable abbrev Roots :=
  f.rootSet L

private def shift (g : Equiv.Perm Pt) : Equiv.Perm Design :=
  g.finsetCongr.finsetCongr

private def value {R : Type*} [CommRing R] (w : Pt → R) (Q : Design) :=
  ∑ s ∈ Q, ∏ i ∈ s, w i

private lemma mapValue {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (w : Pt → R)
    (Q : Design) : g (value w Q) = value (g ∘ w) Q := by simp [value, map_sum, map_prod]

private lemma changeValue {R : Type*} [CommRing R] (g : Equiv.Perm Pt) (w : Pt → R)
    (Q : Design) : value (w ∘ g) Q = value w (shift g Q) := by
  simp [value, shift, Equiv.finsetCongr_apply, Finset.sum_map, Finset.prod_map]

private def pointSet : Finset Design :=
  Finset.univ.image pats

private lemma shifts (g h : Equiv.Perm Pt) (Q : Design) :
    shift (g * h) Q = shift g (shift h Q) := by
  change ((h.trans g).finsetCongr.finsetCongr) Q = _;
  simp only [← Equiv.finsetCongr_trans, Equiv.trans_apply, shift]

private lemma permutes (g : Equiv.Perm Pt) :
    ∃ π : Equiv.Perm Id, ∀ i, shift g (pats i) = pats (π i) := by
  have closed : ∀ (a b : Pt) (i : Id), shift (Equiv.swap a b) (pats i) ∈ pointSet := by
    decide +kernel
  have pi (i : Id) : ∃ j, shift g (pats i) = pats j := by
    induction g using Equiv.Perm.swap_induction_on generalizing i with
    | one =>
      exact
        ⟨i, by
          change ((Equiv.refl Pt).finsetCongr.finsetCongr) _ = _;
          simp only [Equiv.finsetCongr_refl]; rfl⟩
    | swap_mul h a b _ ih =>
      obtain ⟨j, hj⟩ := ih i; rw [shifts, hj]
      simpa [pointSet, eq_comm] using closed a b j
  classical
  choose q h using pi; have inject : Function.Injective pats := by decide +kernel
  have inj : Function.Injective q := fun i j e =>
    inject ((shift g).injective ((h i).trans ((congrArg pats e).trans (h j).symm)))
  exact ⟨Equiv.ofBijective q ((Finite.injective_iff_bijective).mp inj), h⟩

private lemma zMon (R : Type*) [CommRing R] [Nontrivial R] : (ZF R).Monic := by
  dsimp [ZF];
  monicity!

private lemma zDegree (R : Type*) [CommRing R] [Nontrivial R] : (ZF R).natDegree = 7 := by
  dsimp [ZF]; compute_degree!

private lemma zMap {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) :
    (ZF R).map g = ZF T := by simp [ZF]

private abbrev hor {R : Type*} [CommRing R] (x : R) :=
  x ^ 7 - x - 1

private lemma hEval {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (x : T) :
    aeval x (ZF R) = hor x := by simp [ZF, hor]

private lemma sepFld (R : Type*) [Field R] (D : (776887 : R) ≠ 0) : (ZF R).Separable := by
  have H :
    (381024 * X ^ 5 - 444528 * X ^ 4 + 518616 * X ^ 3 - 605052 * X ^ 2 + 705894 * X -
            823543) *
          ZF R +
        (-54432 * X ^ 6 + 63504 * X ^ 5 - 74088 * X ^ 4 + 86436 * X ^ 3 - 100842 * X ^ 2 +
              117649 * X +
            46656) *
          (ZF R).derivative =
      (776887 : R[X]) :=
    by simp [ZF, derivative_sub, map_ofNat]; ring
  refine
    ⟨C (776887 : R)⁻¹ *
        (381024 * X ^ 5 - 444528 * X ^ 4 + 518616 * X ^ 3 - 605052 * X ^ 2 + 705894 * X -
          823543),
      C (776887 : R)⁻¹ *
        (-54432 * X ^ 6 + 63504 * X ^ 5 - 74088 * X ^ 4 + 86436 * X ^ 3 - 100842 * X ^ 2 +
            117649 * X +
          46656),
      ?_⟩;
  rw [mul_assoc, mul_assoc, ← mul_add, H, ← C_ofNat, ← C_mul, inv_mul_cancel₀ D, C_1]

private lemma zSep : f.Separable :=
  sepFld ℚ (by norm_num)

private noncomputable def label : Pt ≃ Roots :=
  (Fintype.equivFinOfCardEq
      (by rw [card_rootSet_eq_natDegree zSep (SplittingField.splits _), zDegree])).symm

private noncomputable def w (i : Pt) : L :=
  (label i).val

local instance conjugatesSplitFact : Fact ((f.map (algebraMap ℚ L)).Splits) :=
  ⟨SplittingField.splits _⟩
private noncomputable abbrev gact : Gal(L/ℚ) →* Equiv.Perm Pt :=
  label.symm.permCongrHom.toMonoidHom.comp ((Gal.galActionHom f L).comp (Gal.restrict f L))

private lemma eqAct (g : Gal(L/ℚ)) (i : Pt) : w (gact g i) = g (w i) := by
  change (label (label.symm _) : L) = _; rw [label.apply_symm_apply];
  exact Gal.galActionHom_restrict f L g (label i)

private lemma wi (i : Pt) : IsIntegral ℤ (w i) :=
  ⟨ZF ℤ, zMon _, by
    change aeval (w i) (ZF ℤ) = 0; rw [hEval];
    have h : aeval (w i) f = 0 := (mem_rootSet.mp (label i).property).2; rw [hEval] at h;
    exact h⟩

private lemma desc {R : Type*} [Field R] [Algebra ℚ R] [FiniteDimensional ℚ R] [IsGalois ℚ R]
    (x : R) (int : IsIntegral ℤ x) (fix : ∀ g : Gal(R/ℚ), g x = x) : ∃ a : ℤ, (a : R) = x :=
  by
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).mpr fix;
  have ri : IsIntegral ℤ r :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ R).restrictScalars ℤ)
          (algebraMap ℚ R).injective).mp
      (hr ▸ int);
  obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := ℤ)).mp ri;
  exact ⟨a, by rw [← hr, ← ha]; simp⟩

private noncomputable abbrev ow (i : Pt) : NumberField.RingOfIntegers L :=
  ⟨w i, wi i⟩

private lemma splitIntegral : ZF (NumberField.RingOfIntegers L) = ∏ i : Pt, (X - C (ow i)) := by
  classical
  apply
    Polynomial.map_injective (algebraMap (NumberField.RingOfIntegers L) L)
      (FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers L) L)
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C];
  change ZF L = ∏ i : Pt, (X - C (w i))
  have inj : Function.Injective w := Subtype.val_injective.comp label.injective
  have cop (i j : Pt) (ij : i ≠ j) : IsCoprime (X - C (w i)) (X - C (w j)) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (inj.ne ij)).isUnit
  have dv :=
    Finset.prod_dvd_of_coprime (t := Finset.univ) (s := fun i => X - C (w i))
      (fun i _ j _ => cop i j) (z := ZF L)
      (fun i _ =>
        dvd_iff_isRoot.mpr
          (by
            change (ZF L).eval (w i) = 0; rw [← zMap (algebraMap ℚ L), eval_map];
            exact (mem_rootSet.mp (label i).2).2))
  exact
    eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
      (zMon _) dv
      (by rw [zDegree, natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]; simp [Pt])

private noncomputable abbrev VP {R : Type*} [CommRing R] (v : Pt → R) : R[X] :=
  ∏ j : Id, (X - C (value v (pats j)))

private lemma vpMap {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (v : Pt → R) :
    (VP v).map g = VP (g ∘ v) := by
  unfold VP; rw [Polynomial.map_prod];
  apply Finset.prod_congr rfl; intro j _; rw [Polynomial.map_sub, map_X, map_C, mapValue g]

private lemma vpPerm {R : Type*} [CommRing R] (v : Pt → R) (g : Equiv.Perm Pt) :
    VP (v ∘ g) = VP v := by
  obtain ⟨a, h⟩ := permutes g; unfold VP; simp_rw [changeValue, h];
  exact Equiv.prod_comp a (fun j : Id ↦ (X - C (value v (pats j)) : R[X]))

private lemma isInt (k : ℕ) : ∃ a : ℤ, (a : L) = (VP w).coeff k := by
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field zSep
  let ι := algebraMap (𝓞 L) L;
  have H : ι ((VP ow).coeff k) = (VP w).coeff k := by rw [← coeff_map, vpMap]; rfl
  apply desc _ (H ▸ ((VP ow).coeff k).isIntegral_coe); intro g
  have eq : g.toRingHom ∘ w = w ∘ gact g := _root_.funext fun j ↦ (eqAct g j).symm
  change g.toRingHom _ = _; rw [← coeff_map, vpMap, eq, vpPerm]

private lemma modular (p : ℕ) [Fact p.Prime] (v : Pt → ZMod p) (inj : Function.Injective v)
    (root : ∀ i, hor (v i) = 0) (a : ℤ) (k : ℕ) (ha : (a : L) = (VP w).coeff k) :
    (a : ZMod p) = (VP v).coeff k := by
  classical
  let number : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance };
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; have pm := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers L) P
  let := mQ; let := lies; let := Ideal.Quotient.field Q;
  let T := NumberField.RingOfIntegers L ⧸ Q; let m := Ideal.Quotient.mk Q;
  let ρ : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have fsplit := congrArg (Polynomial.map m) splitIntegral;
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C] at fsplit
  change ZF T = ∏ j : Pt, (X - C (m (ow j))) at fsplit
  have all (i : Pt) : ∃ j, m (ow j) = ρ (v i) := by
    have h : (ZF T).eval (ρ (v i)) = 0 := by
      rw [← coe_aeval_eq_eval, hEval];
      simpa [hor, map_ofNat] using congrArg ρ (root i)
    rw [fsplit, eval_prod] at h;
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      sub_eq_zero] at h;
    exact h.imp fun j e => e.symm
  choose s hs using all;
  have si : Function.Injective s := fun i j h =>
    inj (ρ.injective ((hs i).symm.trans ((congrArg (fun j => m (ow j)) h).trans (hs j))))
  let σ := Equiv.ofBijective s ((Finite.injective_iff_bijective).mp si);
  have e : (fun i => m (ow (σ i))) = ρ ∘ v := _root_.funext hs
  let ι := algebraMap (𝓞 L) L;
  have aa : (a : 𝓞 L) = (VP ow).coeff k := by
    apply Subtype.ext; change (a : L) = ι _;
    rw [← coeff_map, vpMap]; exact ha
  apply ρ.injective; change ρ (a : ZMod p) = ρ ((VP v).coeff k);
  rw [map_intCast, ← coeff_map, vpMap, ← e]; have sy := vpPerm (m ∘ ow) σ;
  rw [show (fun i ↦ m (ow (σ i))) = (m ∘ ow) ∘ σ by rfl, sy, ← vpMap, coeff_map, ← aa,
    map_intCast]

private def ladd {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as', b :: bs => (a + b) :: ladd as' bs

private def coeffs {R : Type*} [CommRing R] : List R → List R
  | [] => [1]
  | a :: l =>
    let v := coeffs l;
    ladd (0 :: v) (v.map (fun c ↦ -(a * c)))

private noncomputable def enc {R : Type*} [CommRing R] : List R → R[X]
  | [] => 0
  | a :: l => C a + X * enc l

private lemma enc_add {R : Type*} [CommRing R] (a b : List R) :
    enc (ladd a b) = enc a + enc b := by
  induction a generalizing b with
  | nil => simp [ladd, enc]
  | cons x l h =>
    cases b with
    | nil => simp [ladd, enc]
    | cons y m => simp [ladd, enc, h]; ring

private lemma enc_sc {R : Type*} [CommRing R] (a : R) (v : List R) :
    enc (v.map (fun c ↦ -(a * c))) = -(C a * enc v) := by
  induction v with
  | nil => simp [enc]
  | cons x v ih => simp [enc, ih]; ring

private lemma enc_coeffs {R : Type*} [CommRing R] (v : List R) :
    enc (coeffs v) = (v.map (fun x ↦ X - C x)).prod := by
  induction v with
  | nil => simp [coeffs, enc]
  | cons x v ih => rw [coeffs, enc_add, enc_sc, enc, ih]; simp; ring

private lemma enc_at {R : Type*} [CommRing R] (a : List R) (k : ℕ) :
    (enc a).coeff k = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp [enc, List.getD]
  | cons x a ih =>
    cases k with
    | zero => simp [enc, List.getD]
    | succ k => simp [enc, coeff_X_mul, ih, List.getD]

private def arr {R : Type*} [CommRing R] (v : Pt → R) :=
  coeffs (List.ofFn (fun j : Id ↦ value v (pats j)))

private lemma vp_at {R : Type*} [CommRing R] (v : Pt → R) (k : ℕ) :
    (VP v).coeff k = (arr v).getD k 0 := by
  rw [← enc_at, arr, enc_coeffs, List.map_ofFn, List.prod_ofFn]; rfl

private lemma boundCoeffs (xs : List ℂ) (B : ℕ) (hb : ∀ x ∈ xs, ‖x‖ ≤ B) (k : ℕ) :
    ‖((xs.map (fun x ↦ X - C x)).prod.coeff k)‖ ≤ (1 + (B : ℝ)) ^ xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [coeff_one]
  | cons x l ih =>
    let P : ℂ[X] := (l.map (fun x ↦ X - C x)).prod; let b : ℝ := 1 + B;
    have hx : ‖x‖ ≤ B := hb x (by simp);
    have H (i : ℕ) : ‖P.coeff i‖ ≤ b ^ l.length :=
      ih (fun _ h ↦ hb _ (List.mem_cons_of_mem _ h)) i
    change ‖((X - C x) * P).coeff k‖ ≤ b ^ (l.length + 1);
    rw [sub_mul, coeff_sub, coeff_C_mul, pow_succ];
    have M := mul_le_mul hx (H k) (norm_nonneg _) (Nat.cast_nonneg _);
    have w := norm_sub_le ((X * P).coeff k) (x * P.coeff k); rw [norm_mul] at w
    have small : ‖(X * P).coeff k‖ ≤ b ^ l.length := by
      cases k with
      | zero => rw [coeff_X_mul_zero, norm_zero]; positivity
      | succ k => rw [coeff_X_mul]; exact H k
    dsimp [b] at *; linarith

private lemma rootBound (x : ℂ) (h : hor x = 0) : ‖x‖ ≤ 2 := by
  by_contra! H; have eq : x ^ 7 = x + 1 := by dsimp [hor] at h; linear_combination h
  have b := norm_add_le x (1 : ℂ); rw [← eq, norm_pow, norm_one] at b
  have h1 : 2 ^ 6 < ‖x‖ ^ 6 := pow_lt_pow_left₀ H (by norm_num) (by decide)
  nlinarith [mul_nonneg (show 0 ≤ ‖x‖ ^ 6 - 2 by linarith) (norm_nonneg x)]

private abbrev B : ℕ :=
  56

private lemma bounds (k : ℕ) (a : ℤ) (ha : (a : L) = (VP w).coeff k) :
    a.natAbs ≤ (1 + B) ^ 30 := by
  let g : L →ₐ[ℚ] ℂ := IsAlgClosed.lift; let v := g ∘ w;
  have roots (i : Pt) : ‖v i‖ ≤ 2 := by
    apply rootBound;
    have H : aeval (w i) f = 0 := (mem_rootSet.mp (label i).property).2; rw [hEval] at H;
    simpa only [v, Function.comp_apply, hor, map_sub, map_add, map_pow, map_ofNat, map_zero,
      map_one] using congrArg g H
  have shape : ∀ j : Id, (pats j).card = 7 ∧ ((pats j).filter (fun e ↦ e.card ≠ 3)) = ∅ := by
    decide +kernel
  have vb (j : Id) : ‖value v (pats j)‖ ≤ B := by
    apply (norm_sum_le ..).trans;
    calc
      _ ≤ ∑ _ ∈ pats j, (2 : ℝ) ^ 3 := by
        apply Finset.sum_le_sum; intro e he;
        have H := (Finset.filter_eq_empty_iff.mp (shape j).2) he; rw [norm_prod];
        simpa [not_ne_iff.mp H] using
          Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (v i)) (fun i _ ↦ roots i) (s := e)
      _ = _ := by norm_num [(shape j).1, B]
  have z := congrArg g ha; change g.toRingHom _ = g.toRingHom _ at z;
  rw [map_intCast, ← coeff_map, vpMap] at z
  let V := List.ofFn (fun j : Id ↦ value v (pats j));
  have H :=
    boundCoeffs V B (by intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact vb j) k
  have E : (V.map (fun x ↦ X - C x)).prod = VP v := by
    dsimp only [V];
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  change (a : ℂ) = (VP v).coeff k at z
  rw [E, show V.length = 30 by simp [V], ← z, Complex.norm_intCast, ← Int.cast_abs, ←
    Int.natCast_natAbs, Int.cast_natCast] at H;
  exact_mod_cast H

private abbrev target : List ℤ :=
  [908669408752, -8967138493159, 86898016277732, -20174070143976, 2194955851571,
    5036465738969, -1113313995493, -161351015189, -37566559093, -2751591619, 42734181525,
    3331466733, 2233850724, 372123787, -1446128222, -206927784, 100809363, 11378339, -303506,
    3310979, 179004, -470596, -13440, 16807, -2828, 0, 609, 0, -42, 0, 1]

private noncomputable abbrev RP (R : Type*) [CommRing R] : R[X] :=
  (enc target).map (Int.castRingHom R)

private abbrev primes : Fin 10 → ℕ :=
  ![20959, 55441, 105401, 175837, 177127, 339821, 348889, 690059, 692821, 700703]

private abbrev witness : Fin 10 → Pt → ℕ :=
  ![![7882, 8850, 11208, 11363, 11843, 14527, 18163],
    ![3461, 25840, 30337, 34736, 38839, 39653, 48898],
    ![6108, 25222, 33056, 41403, 47038, 73866, 89510],
    ![53096, 60169, 74473, 105928, 107587, 148307, 153788],
    ![5944, 15609, 43590, 51408, 96288, 148544, 169998],
    ![5613, 124026, 129320, 245263, 255884, 287834, 311344],
    ![11626, 114137, 181077, 210962, 249563, 298895, 329296],
    ![5149, 205403, 366036, 476148, 503443, 519044, 685013],
    ![154662, 479921, 517912, 530215, 535130, 617682, 628583],
    ![103458, 273495, 347166, 396937, 411327, 632738, 637691]]

private def vv (i : Fin 10) (j : Pt) : ZMod (primes i) :=
  witness i j

private lemma crt_exact : VP w = RP L := by
  have prime : ∀ i : Fin 10, (primes i).Prime := by
    intro i;
    fin_cases i <;> norm_num [primes, Matrix.cons_val]
  have checks :
    ∀ i : Fin 10,
      Function.Injective (vv i) ∧
        (∀ j, hor (vv i j) = 0) ∧
          arr (vv i) = target.map (fun x : ℤ ↦ (x : ZMod (primes i))) :=
    by intro i; fin_cases i <;> decide +kernel
  ext k; obtain ⟨a, ha⟩ := isInt k; let b := target.getD k 0;
  have hb : b.natAbs ≤ (1 + B) ^ 30 := by
    by_cases hk : k < 31
    · exact
        (by decide +kernel : ∀ i : Fin 31, (target.getD i.val 0).natAbs ≤ (1 + B) ^ 30)
          ⟨k, hk⟩
    · have z : b = 0 := by
        change target.getD k 0 = 0;
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by change 31 ≤ k; omega)]; rfl
      simp [z]
  have cm (i : Fin 10) : (primes i : ℤ) ∣ (a - b) := by
    let _ : Fact (primes i).Prime := ⟨prime i⟩; obtain ⟨iv, rv, cv⟩ := checks i;
    have c := modular _ (vv i) iv rv a k ha; rw [vp_at, cv] at c
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; rw [Int.cast_sub, sub_eq_zero];
    have lift (l : List ℤ) (j : ℕ) :
      (l.map (fun z : ℤ ↦ (z : ZMod (primes i)))).getD j 0 =
        ((l.getD j 0 : ℤ) : ZMod (primes i)) := by
      induction l generalizing j with
      | nil => simp [List.getD]
      | cons t l ih =>
        cases j with
        | zero => rfl
        | succ j => exact ih j
    exact c.trans (lift target k)
  let M := ∏ i : Fin 10, primes i;
  have pair : ∀ i j : Fin 10, i ≠ j → (primes i).Coprime (primes j) := by decide +kernel
  have dz : (∏ i : Fin 10, (primes i : ℤ)) ∣ (a - b) :=
    Finset.prod_dvd_of_coprime (fun i _ j _ ij ↦ Nat.isCoprime_iff_coprime.mpr (pair i j ij))
      (fun i _ ↦ cm i)
  have dv : M ∣ (a - b).natAbs := by
    rw [← Nat.cast_prod] at dz;
    simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using dz
  have sm : (a - b).natAbs < M :=
    (Int.natAbs_sub_le a b).trans_lt
      ((Nat.add_le_add (bounds k a ha) hb).trans_lt
        (by decide +kernel : (1 + B) ^ 30 + (1 + B) ^ 30 < M))
  have eq : a = b :=
    sub_eq_zero.mp
      (by by_contra ne; exact sm.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dv));
  rw [← ha, eq, RP, coeff_map, enc_at]; rfl

private lemma fixed_base {p : ℕ} [P : Fact p.Prime] (T : Type*) [Field T] [Algebra (ZMod p) T]
    (x : T) : x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) T a = x := by
  classical
  let F := (X ^ p - X : (ZMod p)[X]);
  have M : F.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast P.out.one_lt)
  have H : F.roots = Finset.univ.val := by
    simpa [F, ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have eq : (∏ i : ZMod p, (X - C i)) = F := by
    rw [Finset.prod_eq_multiset_prod, ← H];
    apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq M;
    rw [H, Finset.card_val, Finset.card_univ, ZMod.card, natDegree_X_pow_sub_X P.out.one_lt]
  have e := congrArg (Polynomial.aeval x) eq;
  change _ = aeval x (X ^ p - X : (ZMod p)[X]) at e;
  simp only [map_prod, map_sub, map_pow, aeval_X, aeval_C] at e
  rw [← sub_eq_zero, ← e, Finset.prod_eq_zero_iff];
  simp only [Finset.mem_univ, true_and, sub_eq_zero]; exact exists_congr fun a ↦ eq_comm

private lemma frob (p : ℕ) [Pr : Fact p.Prime] (Good : (ZF (ZMod p)).Separable) (kk : ℕ)
    (exp : ∀ (T : Type) [Field T] [CharP T p], ∀ x : T, hor x = 0 → x ^ (p ^ kk) = x) :
    ∃ g : Gal(L/ℚ),
      (gact g).support.card =
          Fintype.card Pt - (Finset.univ.filter (fun x : ZMod p ↦ hor x = 0)).card ∧
        (gact g) ^ kk = 1 := by
  classical
  let F := ZF ℤ; have eq : rat F = f := zMap _; have me : modp F p = ZF (ZMod p) := zMap _
  let claim (q : ℚ[X]) :=
    let _ : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) :=
      ⟨SplittingField.splits q⟩;
    ∀ e : Pt ≃ q.rootSet q.SplittingField,
      ∃ h : q.Gal,
        let P := e.symm.permCongr (Gal.galActionHom q q.SplittingField h);
        P.support.card =
            Fintype.card Pt - (Finset.univ.filter (fun x : ZMod p ↦ hor x = 0)).card ∧
          P ^ kk = 1
  have A : claim (rat F) := by
    intro e; apply specialize (F := F) (zMon ℤ) (eq ▸ zSep) p (me ▸ Good);
    intro T fld ft alg _ h r inj all mem fr
    let _ : CharP T p := charP_of_injective_algebraMap (algebraMap (ZMod p) T).injective p
    let P := e.symm.permCongr (act F h); let v := r ∘ e;
    have vi : Function.Injective v := inj.comp e.injective
    have action (j : Pt) : v (P j) = v j ^ p := by
      change r (e (e.symm _)) = _;
      rw [e.apply_symm_apply]; exact fr _
    have root (j : Pt) : hor (v j) = 0 := by
      have b := (mem_rootSet.mp (mem (e j))).2;
      rw [me, hEval] at b; exact b
    let S := Finset.univ.filter (fun a : ZMod p ↦ hor a = 0); let D := P.supportᶜ;
    let ρ := algebraMap (ZMod p) T
    have images : S.image ρ = D.image v := by
      ext x; constructor
      · intro hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx;
        have ha' : hor a = 0 := (Finset.mem_filter.mp ha).2
        have mema : ρ a ∈ (modp F p).rootSet T := by
          rw [me, mem_rootSet, hEval];
          exact
            ⟨(zMon _).ne_zero, by
              simpa only [ρ, hor, map_add, map_sub, map_pow, map_ofNat, map_one,
                map_zero] using congrArg ρ ha'⟩
        obtain ⟨i, hi⟩ := all _ mema; let j := e.symm i;
        have vj : v j = ρ a := by
          dsimp only [v, j, Function.comp_apply];
          rw [e.apply_symm_apply]; exact hi
        apply Finset.mem_image.mpr; refine ⟨j, ?_, vj⟩; change j ∈ P.supportᶜ;
        rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]; apply vi; rw [action, vj];
        exact (fixed_base T _).mpr ⟨a, rfl⟩
      · intro hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; change j ∈ P.supportᶜ at hj;
        rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at hj;
        obtain ⟨a, ha⟩ := (fixed_base T _).mp (by rw [← action, hj]);
        apply Finset.mem_image.mpr;
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩; apply ρ.injective;
        have q := root j; rw [← ha] at q; simpa [hor, map_ofNat, ρ] using q
    have cards := congrArg Finset.card images;
    rw [Finset.card_image_of_injective _ ρ.injective, Finset.card_image_of_injective _ vi,
      Finset.card_compl] at cards
    refine ⟨h, ?_, ?_⟩
    · change P.support.card = Fintype.card Pt - S.card;
      have le := Finset.card_le_univ P.support; omega
    · change P ^ kk = 1; apply Equiv.ext; intro j; apply vi; rw [pow_action action];
      exact exp T _ (root j)
  have ⟨s, hs⟩ := (show claim f from eq ▸ A) label;
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field zSep;
  obtain ⟨g, hg⟩ := Gal.restrict_surjective f L s; refine ⟨g, ?_⟩;
  change
    (label.symm.permCongr (Gal.galActionHom f L (Gal.restrict f L g))).support.card = _ ∧
      (label.symm.permCongr (Gal.galActionHom f L (Gal.restrict f L g))) ^ kk = 1;
  rw [hg]; exact hs

private instance primeLongCycle : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private instance primeOrderCycle : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance primeSwap : Fact (Nat.Prime 191) :=
  ⟨by decide +kernel⟩

private lemma longCycle : ∃ h ∈ gact.range, orderOf h = 7 ∧ h.support.card = 7 := by
  have pow (T : Type) [Field T] [CharP T 2] (x : T) (hx : hor x = 0) : x ^ (2 ^ 7) = x := by
    have hp : (2 : T) = 0 := CharP.cast_eq_zero T 2
    have h2 : x ^ 2 = x ^ 2 :=
      calc
        _ = (x) ^ 2 := by ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (0) * hx + (0) * hp
    have h4 : x ^ 4 = x ^ 4 :=
      calc
        _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (0) * hx + (0) * hp
    have h8 : x ^ 8 = x ^ 2 + x :=
      calc
        _ = (x ^ 4) ^ 2 := by rw [← h4]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (x) * hx + (0) * hp
    have h16 : x ^ 16 = x ^ 4 + x ^ 2 :=
      calc
        _ = (x ^ 2 + x) ^ 2 := by rw [← h8]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (0) * hx + (x ^ 3) * hp
    have h32 : x ^ 32 = x ^ 4 + x ^ 2 + x :=
      calc
        _ = (x ^ 4 + x ^ 2) ^ 2 := by rw [← h16]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (x) * hx + (x ^ 6) * hp
    have h64 : x ^ 64 = x ^ 4 + x :=
      calc
        _ = (x ^ 4 + x ^ 2 + x) ^ 2 := by rw [← h32]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination (x) * hx + (x ^ 6 + x ^ 5 + x ^ 3 + x ^ 2) * hp
    have h128 : x ^ 128 = x :=
      calc
        _ = (x ^ 4 + x) ^ 2 := by rw [← h64]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (x) * hx + (x ^ 5 + x ^ 2) * hp
    exact h128
  obtain ⟨g, H, F⟩ := frob 2 (sepFld _ (by decide +kernel)) 7 pow;
  have c : (gact g).support.card = 7 := H.trans (by decide +kernel);
  exact
    ⟨_, ⟨g, rfl⟩,
      orderOf_eq_prime F
        (fun id ↦ by rw [id, Equiv.Perm.support_one, Finset.card_empty] at c; contradiction),
      c⟩

private lemma swapElt : ∃ h ∈ gact.range, h.IsSwap := by
  obtain ⟨g, H, _⟩ := frob 191 (sepFld _ (by decide +kernel)) 0 (fun _ _ _ x _ ↦ by simp);
  exact ⟨_, ⟨g, rfl⟩, Equiv.Perm.card_support_eq_two.mp (H.trans (by decide +kernel))⟩

private lemma full : gact.range = ⊤ := by
  obtain ⟨y, hy, o, c⟩ := longCycle; obtain ⟨t, ht, T⟩ := swapElt
  apply top_unique;
  rw [←
    Equiv.Perm.closure_prime_cycle_swap (σ := y) (τ := t) (by decide)
      (Equiv.Perm.isCycle_of_prime_order'' (by decide) o)
      ((Finset.card_eq_iff_eq_univ y.support).mp c) T,
    Subgroup.closure_le];
  exact Set.insert_subset (by exact hy) (Set.singleton_subset_iff.mpr ht)

private noncomputable abbrev valR (i : Id) : L :=
  value w (pats i)

private lemma w_inj : Function.Injective w :=
  Subtype.val_injective.comp label.injective

private lemma g_inj : Function.Injective gact := by
  intro a b eq; apply AlgEquiv.ext; intro x; have E := SplittingField.adjoin_rootSet f
  apply (AlgHom.mem_equalizer a.toAlgHom b.toAlgHom _).mp;
  apply
    (show (⊤ : Subalgebra ℚ L) ≤ AlgHom.equalizer a.toAlgHom b.toAlgHom from ?_)
      (Algebra.mem_top)
  rw [← E]; apply Algebra.adjoin_le_iff.mpr; intro x hx;
  obtain ⟨j, h⟩ := label.surjective ⟨x, hx⟩; change a x = b x;
  have Z : w j = x := congrArg Subtype.val h; rw [← Z, ← eqAct, ← eqAct, eq]

private noncomputable abbrev gall : Gal(L/ℚ) ≃* Equiv.Perm Pt :=
  MulEquiv.ofBijective gact ⟨g_inj, MonoidHom.range_eq_top.mp full⟩

private instance goodGal : IsGalois ℚ L :=
  IsGalois.of_separable_splitting_field zSep

private lemma degreeL : Module.finrank ℚ L = Nat.factorial (Fintype.card Pt) := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr gall.toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card]

private lemma allDistinct : Function.Injective valR := by
  classical
  let p := primes 0; let _ : Fact p.Prime := ⟨by norm_num [p, primes, Matrix.cons_val]⟩;
  let v := vv 0
  have root : ∀ j, hor (v j) = 0 := by decide +kernel
  have inj : Function.Injective v := by decide +kernel
  have I : Function.Injective (fun j : Id ↦ value v (pats j)) := by decide +kernel
  let number : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance };
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; have pm := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers L) P
  let := mQ; let := lies; let := Ideal.Quotient.field Q;
  let T := NumberField.RingOfIntegers L ⧸ Q; let m := Ideal.Quotient.mk Q;
  let ρ : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have fsplit := congrArg (Polynomial.map m) splitIntegral;
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C] at fsplit
  change ZF T = ∏ j : Pt, (X - C (m (ow j))) at fsplit
  have all (i : Pt) : ∃ j, m (ow j) = ρ (v i) := by
    have h : (ZF T).eval (ρ (v i)) = 0 := by
      rw [← coe_aeval_eq_eval, hEval];
      simpa only [hor, map_add, map_pow, map_ofNat, map_zero, map_one, map_sub] using
        congrArg ρ (root i)
    rw [fsplit, eval_prod] at h;
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      sub_eq_zero] at h;
    exact h.imp fun j e => e.symm
  choose s hs using all;
  have si : Function.Injective s := fun i j h =>
    inj (ρ.injective ((hs i).symm.trans ((congrArg (fun j => m (ow j)) h).trans (hs j))))
  let σ := Equiv.ofBijective s ((Finite.injective_iff_bijective).mp si);
  have e : (fun i => m (ow (σ i))) = ρ ∘ v := _root_.funext hs
  intro i j eq; let ι := algebraMap (𝓞 L) L
  have E : value ow (pats i) = value ow (pats j) :=
    (FaithfulSMul.algebraMap_injective (𝓞 L) L) (by rw [mapValue, mapValue]; exact eq)
  have E' : value (m ∘ ow) (pats i) = value (m ∘ ow) (pats j) := by
    simpa only [mapValue] using congrArg m E
  obtain ⟨π, hπ⟩ := permutes σ;
  have H (j : Id) : ρ (value v (pats j)) = value (m ∘ ow) (pats (π j)) := by
    rw [mapValue, ← e]; change value ((m ∘ ow) ∘ σ) _ = _; rw [changeValue, hπ]
  obtain ⟨i', rfl⟩ := π.surjective i; obtain ⟨j', rfl⟩ := π.surjective j;
  exact congrArg π (I (ρ.injective ((H i').trans (E'.trans (H j').symm))))

private def codes : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (n + 1) × codes n

private def conv : (n : ℕ) → codes n ≃ Equiv.Perm (Fin n)
  | 0 => (Equiv.ofUnique Unit (Equiv.Perm (Fin 0)))
  | n + 1 => (Equiv.prodCongr (Equiv.refl _) (conv n)).trans Equiv.Perm.decomposeFin.symm

private def allCodes : (n : ℕ) → List (codes n)
  | 0 => [()]
  | n + 1 => (List.finRange (n + 1)).flatMap (fun i ↦ (allCodes n).map (fun a ↦ (i, a)))

private lemma covers (n : ℕ) (c : codes n) : c ∈ allCodes n := by
  induction n with
  | zero => cases c; exact List.mem_cons_self
  | succ n ih =>
    obtain ⟨a, b⟩ := c; apply List.mem_flatMap.mpr
    exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, ih b, rfl⟩⟩

private def allPerms (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  (allCodes n).map (conv n)

private lemma allPerms_finset (n : ℕ) : (allPerms n).toFinset = Finset.univ := by
  ext g;
  simpa [allPerms] using
    (show ∃ c ∈ allCodes n, conv n c = g from
      ⟨(conv n).symm g, covers .., (conv n).apply_symm_apply g⟩)

private lemma noDup : (allPerms 7).Nodup := by
  apply Multiset.coe_nodup.mp;
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp;
  change (allPerms 7).toFinset.card = (allPerms 7).length;
  rw [allPerms_finset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide +kernel

private noncomputable abbrev dstab : Subgroup (Equiv.Perm Pt) :=
  { carrier := {g | shift g (pats 0) = pats 0},
    one_mem' := by
      change (Equiv.refl Pt).finsetCongr.finsetCongr _ = _;
      simp only [Equiv.finsetCongr_refl]; rfl,
    mul_mem' := by
      intro a b ha hb; change shift (a * b) _ = _;
      rw [shifts, show shift b (pats 0) = pats 0 from hb,
        show shift a (pats 0) = pats 0 from ha],
    inv_mem' := by
      intro a ha; apply (shift a).injective;
      change shift a (shift a⁻¹ (pats 0)) = shift a (pats 0);
      rw [← shifts, mul_inv_cancel, show shift a (pats 0) = pats 0 from ha];
      change (Equiv.refl Pt).finsetCongr.finsetCongr _ = _;
      simp only [Equiv.finsetCongr_refl]; rfl }

private lemma allCount (H : Subgroup (Equiv.Perm Pt)) (test : Equiv.Perm Pt → Bool)
    (A : ∀ g, test g = true ↔ g ∈ H) : Nat.card H = ((allPerms 7).filter test).length := by
  classical
  rw [← List.toFinset_card_of_nodup (noDup.filter test), List.toFinset_filter,
    allPerms_finset, Nat.card_eq_fintype_card]
  change Fintype.card { g : Equiv.Perm Pt // g ∈ H } = _; rw [Fintype.card_subtype]; congr 1;
  ext g; simpa using (A g).symm

private lemma val_shift (g : Gal(L/ℚ)) (j : Id) :
    g (valR j) = value w (shift (gact g) (pats j)) := by
  change g.toRingHom _ = _;
  rw [mapValue,
    show g.toRingHom ∘ w = w ∘ gact g from _root_.funext (fun i ↦ (eqAct g i).symm),
    changeValue]

private lemma eq_design (g : Equiv.Perm Pt) (i j : Id) :
    value w (shift g (pats i)) = valR j ↔ shift g (pats i) = pats j := by
  obtain ⟨q, h⟩ := permutes g; rw [h]; constructor
  · intro eq; exact congrArg pats (allDistinct eq)
  · exact congrArg (value w)

private lemma fixing (x : L) (g : Gal(L/ℚ)) :
    g ∈ (IntermediateField.adjoin ℚ { x }).fixingSubgroup ↔ g x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro h; exact h _ (IntermediateField.mem_adjoin_simple_self ℚ x)
  · intro e y h;
    induction h using IntermediateField.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact e
    | algebraMap a => exact g.commutes a
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]

private noncomputable abbrev K :=
  IntermediateField.adjoin ℚ {valR 0}

private lemma st_eq : K.fixingSubgroup = dstab.comap gact := by
  ext g;
  rw [fixing, val_shift, eq_design]; rfl

private lemma same_card (M : Subgroup (Equiv.Perm Pt)) :
    Nat.card (M.comap gact) = Nat.card M := by
  let H := M.comap gact;
  have eq : H.map gact = M := Subgroup.map_comap_eq_self_of_surjective gall.surjective _;
  exact
    (Nat.card_congr (H.equivMapOfInjective gact g_inj).toEquiv).trans
      (Nat.card_congr (MulEquiv.subgroupCongr eq).toEquiv)

private lemma rank_eq (K : IntermediateField ℚ L) :
    Module.finrank ℚ K * Nat.card K.fixingSubgroup = 5040 := by
  have h := IntermediateField.finrank_fixedField_eq_card K.fixingSubgroup;
  rw [IsGalois.fixedField_fixingSubgroup] at h; rw [← h, Module.finrank_mul_finrank, degreeL];
  decide

private lemma st_count : Nat.card dstab = 168 := by
  rw [allCount dstab (fun g ↦ decide (shift g (pats 0) = pats 0))
      (fun _ ↦ decide_eq_true_iff)];
  decide +kernel

private lemma degreeK : Module.finrank ℚ K = 30 := by
  have H := rank_eq K;
  rw [st_eq, same_card, st_count] at H; omega

private lemma rpFormula (R : Type*) [CommRing R] :
    RP R =
      X ^ 30 - 42 * X ^ 28 + 609 * X ^ 26 - 2828 * X ^ 24 + 16807 * X ^ 23 - 13440 * X ^ 22 -
                                                  470596 * X ^ 21 +
                                                179004 * X ^ 20 +
                                              3310979 * X ^ 19 -
                                            303506 * X ^ 18 +
                                          11378339 * X ^ 17 +
                                        100809363 * X ^ 16 -
                                      206927784 * X ^ 15 -
                                    1446128222 * X ^ 14 +
                                  372123787 * X ^ 13 +
                                2233850724 * X ^ 12 +
                              3331466733 * X ^ 11 +
                            42734181525 * X ^ 10 -
                          2751591619 * X ^ 9 -
                        37566559093 * X ^ 8 -
                      161351015189 * X ^ 7 -
                    1113313995493 * X ^ 6 +
                  5036465738969 * X ^ 5 +
                2194955851571 * X ^ 4 -
              20174070143976 * X ^ 3 +
            86898016277732 * X ^ 2 -
          8967138493159 * X +
        908669408752 :=
  by
  dsimp only [RP, target, enc];
  simp only [Polynomial.map_add, Polynomial.map_mul, map_X, C_0, C_1, C_neg, C_ofNat,
    Polynomial.map_zero, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_one];
  ring

private lemma RPmon (R : Type*) [CommRing R] [Nontrivial R] : (RP R).Monic := by
  rw [rpFormula]; monicity!

private lemma RPdeg (R : Type*) [CommRing R] [Nontrivial R] : (RP R).natDegree = 30 := by
  rw [rpFormula]; compute_degree!

private lemma minVal : minpoly ℚ (valR 0) = RP ℚ := by
  have h : (RP L).IsRoot (valR 0) := by
    rw [← crt_exact, IsRoot.def, VP, eval_prod];
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Id)); simp [valR]
  have D : aeval (valR 0) (RP ℚ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map];
    have E : (RP ℚ).map (algebraMap ℚ L) = RP L := by rw [RP, map_map]; congr 1
    rw [E]; exact h
  symm;
  apply
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ _)) (RPmon _)
      (minpoly.dvd _ _ D);
  rw [RPdeg, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ _)]; exact degreeK.ge

private lemma copCong {k : Type*} [Field k] {a b d : k[X]} (H : d ∣ a - b)
    (C : IsCoprime d b) : IsCoprime d a := by
  obtain ⟨q, h⟩ := H; have E : a = b + d * q := by linear_combination h
  rw [E]; exact C.add_mul_left_right _

private noncomputable abbrev fac2x0 : (ZMod 2)[X] :=
  X

private lemma irrfac2x0 : Irreducible fac2x0 := by
  apply Polynomial.irreducible_of_degree_eq_one;
  rw [degree_eq_natDegree
      (by dsimp [fac2x0]; exact (by monicity! : (X : (ZMod 2)[X]).Monic).ne_zero)];
  have D : fac2x0.natDegree = 1 := by dsimp [fac2x0]; compute_degree!
  rw [D]; rfl

private noncomputable abbrev fac2x1 : (ZMod 2)[X] :=
  X + 1

private lemma irrfac2x1 : Irreducible fac2x1 := by
  apply Polynomial.irreducible_of_degree_eq_one;
  rw [degree_eq_natDegree
      (by dsimp [fac2x1]; exact (by monicity! : (X + 1 : (ZMod 2)[X]).Monic).ne_zero)];
  have D : fac2x1.natDegree = 1 := by dsimp [fac2x1]; compute_degree!
  rw [D]; rfl

private noncomputable abbrev fac2x2 : (ZMod 2)[X] :=
  X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 1

private lemma irrfac2x2 : Irreducible fac2x2 := by
  let G := fac2x2; have D : G.natDegree = 7 := by dsimp [G, fac2x2]; compute_degree!
  have primeEq : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (2 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + 1 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change AdjoinRoot.mk G (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 1) = 0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h8 : x ^ 8 = x ^ 4 + x + 1 :=
    calc
      _ = (x ^ 4) ^ 2 := by rw [← h4]; ring
      _ = _ := by linear_combination (x - 1) * hx + (-x) * hp
  have h16 : x ^ 16 = x ^ 4 + x ^ 2 + x :=
    calc
      _ = (x ^ 4 + x + 1) ^ 2 := by rw [← h8]; ring
      _ = _ := by linear_combination (x - 1) * hx + (x ^ 5 + x ^ 4 + 1) * hp
  have h32 : x ^ 32 = x ^ 2 + x + 1 :=
    calc
      _ = (x ^ 4 + x ^ 2 + x) ^ 2 := by rw [← h16]; ring
      _ = _ := by linear_combination (x - 1) * hx + (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 - x) * hp
  have h64 : x ^ 64 = x ^ 4 + x ^ 2 + 1 :=
    calc
      _ = (x ^ 2 + x + 1) ^ 2 := by rw [← h32]; ring
      _ = _ := by linear_combination (0) * hx + (x ^ 3 + x ^ 2 + x) * hp
  have h128 : x ^ 128 = x :=
    calc
      _ = (x ^ 4 + x ^ 2 + 1) ^ 2 := by rw [← h64]; ring
      _ = _ := by linear_combination (x - 1) * hx + (x ^ 6 + 2 * x ^ 4 + x ^ 2 - x + 1) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h128
  · intro m hm ne;
    have cases : m = 1 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 7);
      have le := Nat.le_of_dvd (by decide : 0 < 7) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl
    · apply copCong (b := (X ^ 2 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 2 - x) - (x ^ 2 - x) = 0; rw [h2]; ring
      · refine ⟨1, X ^ 5 + X ^ 3, ?_⟩;
        change (1) * (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 1) + (X ^ 5 + X ^ 3) * (X ^ 2 - X) = 1;
        linear_combination (X ^ 7 + X ^ 5) * primeEq

private noncomputable abbrev fac2x3 : (ZMod 2)[X] :=
  X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1

private lemma irrfac2x3 : Irreducible fac2x3 := by
  let G := fac2x3; have D : G.natDegree = 7 := by dsimp [G, fac2x3]; compute_degree!
  have primeEq : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (2 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 7 + x ^ 5 + x ^ 4 + x ^ 3 + 1 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change AdjoinRoot.mk G (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1) = 0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h8 : x ^ 8 = x ^ 6 + x ^ 5 + x ^ 4 + x :=
    calc
      _ = (x ^ 4) ^ 2 := by rw [← h4]; ring
      _ = _ := by linear_combination (x) * hx + (-x ^ 6 - x ^ 5 - x ^ 4 - x) * hp
  have h16 : x ^ 16 = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + 1 :=
    calc
      _ = (x ^ 6 + x ^ 5 + x ^ 4 + x) ^ 2 := by rw [← h8]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 - x ^ 2 - 4 * x - 1) * hx +
            (2 * x ^ 6 + 3 * x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 + 2 * x) * hp
  have h32 : x ^ 32 = x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 :=
    calc
      _ = (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + 1) ^ 2 := by rw [← h16]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 - 2 * x - 3) * hx +
            (x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 - x ^ 2 + x + 2) * hp
  have h64 : x ^ 64 = x ^ 5 + 1 :=
    calc
      _ = (x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2) ^ 2 := by rw [← h32]; ring
      _ = _ := by
        linear_combination
          (x ^ 3 + 2 * x ^ 2 + 2 * x + 1) * hx +
            (-x ^ 6 - 2 * x ^ 5 - x ^ 4 - x ^ 3 - x ^ 2 - x - 1) * hp
  have h128 : x ^ 128 = x :=
    calc
      _ = (x ^ 5 + 1) ^ 2 := by rw [← h64]; ring
      _ = _ := by linear_combination (x ^ 3 - x - 1) * hx + (2 * x ^ 5 + x ^ 4 + 1) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h128
  · intro m hm ne;
    have cases : m = 1 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 7);
      have le := Nat.le_of_dvd (by decide : 0 < 7) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl
    · apply copCong (b := (X ^ 2 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 2 - x) - (x ^ 2 - x) = 0; rw [h2]; ring
      · refine ⟨1, X ^ 5 + X ^ 4 + X ^ 2, ?_⟩;
        change
          (1) * (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1) + (X ^ 5 + X ^ 4 + X ^ 2) * (X ^ 2 - X) =
            1;
        linear_combination (X ^ 7 + X ^ 4) * primeEq

private noncomputable abbrev fac2x4 : (ZMod 2)[X] :=
  X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + 1

private lemma irrfac2x4 : Irreducible fac2x4 := by
  let G := fac2x4; have D : G.natDegree = 7 := by dsimp [G, fac2x4]; compute_degree!
  have primeEq : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (2 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 7 + x ^ 4 + x ^ 3 + x ^ 2 + 1 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change AdjoinRoot.mk G (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + 1) = 0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h8 : x ^ 8 = x ^ 5 + x ^ 4 + x ^ 3 + x :=
    calc
      _ = (x ^ 4) ^ 2 := by rw [← h4]; ring
      _ = _ := by linear_combination (x) * hx + (-x ^ 5 - x ^ 4 - x ^ 3 - x) * hp
  have h16 : x ^ 16 = x ^ 3 + x + 1 :=
    calc
      _ = (x ^ 5 + x ^ 4 + x ^ 3 + x) ^ 2 := by rw [← h8]; ring
      _ = _ := by
        linear_combination
          (x ^ 3 + 2 * x ^ 2 + 3 * x + 1) * hx +
            (-2 * x ^ 5 - 2 * x ^ 4 - 3 * x ^ 3 - x ^ 2 - 2 * x - 1) * hp
  have h32 : x ^ 32 = x ^ 6 + x ^ 2 + 1 :=
    calc
      _ = (x ^ 3 + x + 1) ^ 2 := by rw [← h16]; ring
      _ = _ := by linear_combination (0) * hx + (x ^ 4 + x ^ 3 + x) * hp
  have h64 : x ^ 64 = x ^ 6 + x ^ 5 + x :=
    calc
      _ = (x ^ 6 + x ^ 2 + 1) ^ 2 := by rw [← h32]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 - x ^ 2 + x - 1) * hx + (x ^ 6 - x ^ 5 + x ^ 4 + 2 * x ^ 2 - x + 1) * hp
  have h128 : x ^ 128 = x :=
    calc
      _ = (x ^ 6 + x ^ 5 + x) ^ 2 := by rw [← h64]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 + 2 * x ^ 4 + x ^ 3 - x ^ 2 - 3 * x - 2) * hx +
            (x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x + 1) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h128
  · intro m hm ne;
    have cases : m = 1 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 7);
      have le := Nat.le_of_dvd (by decide : 0 < 7) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl
    · apply copCong (b := (X ^ 2 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 2 - x) - (x ^ 2 - x) = 0; rw [h2]; ring
      · refine ⟨1, X ^ 5 + X ^ 4 + X ^ 3 + X, ?_⟩;
        change
          (1) * (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + 1) +
              (X ^ 5 + X ^ 4 + X ^ 3 + X) * (X ^ 2 - X) =
            1;
        linear_combination (X ^ 7 + X ^ 3) * primeEq

private noncomputable abbrev fac2x5 : (ZMod 2)[X] :=
  X ^ 7 + X ^ 5 + X ^ 3 + X + 1

private lemma irrfac2x5 : Irreducible fac2x5 := by
  let G := fac2x5; have D : G.natDegree = 7 := by dsimp [G, fac2x5]; compute_degree!
  have primeEq : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (2 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 7 + x ^ 5 + x ^ 3 + x + 1 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change AdjoinRoot.mk G (X ^ 7 + X ^ 5 + X ^ 3 + X + 1) = 0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h8 : x ^ 8 = x ^ 6 + x ^ 4 + x ^ 2 + x :=
    calc
      _ = (x ^ 4) ^ 2 := by rw [← h4]; ring
      _ = _ := by linear_combination (x) * hx + (-x ^ 6 - x ^ 4 - x ^ 2 - x) * hp
  have h16 : x ^ 16 = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x :=
    calc
      _ = (x ^ 6 + x ^ 4 + x ^ 2 + x) ^ 2 := by rw [← h8]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 + x ^ 3 + x + 2) * hx + (-x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 - 2 * x - 1) * hp
  have h32 : x ^ 32 = x ^ 5 + x ^ 2 :=
    calc
      _ = (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x) ^ 2 := by rw [← h16]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2) * hx +
            (-2 * x ^ 5 - x ^ 4 - 2 * x ^ 3 - x ^ 2) * hp
  have h64 : x ^ 64 = x ^ 4 + x ^ 3 + x ^ 2 + x :=
    calc
      _ = (x ^ 5 + x ^ 2) ^ 2 := by rw [← h32]; ring
      _ = _ := by linear_combination (x ^ 3 - x + 2) * hx + (-x ^ 5 - 2 * x ^ 3 - x - 1) * hp
  have h128 : x ^ 128 = x :=
    calc
      _ = (x ^ 4 + x ^ 3 + x ^ 2 + x) ^ 2 := by rw [← h64]; ring
      _ = _ := by linear_combination (x + 2) * hx + (x ^ 6 + x ^ 5 + x ^ 4 - 2 * x - 1) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h128
  · intro m hm ne;
    have cases : m = 1 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 7);
      have le := Nat.le_of_dvd (by decide : 0 < 7) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl
    · apply copCong (b := (X ^ 2 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 2 - x) - (x ^ 2 - x) = 0; rw [h2]; ring
      · refine ⟨1, X ^ 5 + X ^ 4 + X + 1, ?_⟩;
        change
          (1) * (X ^ 7 + X ^ 5 + X ^ 3 + X + 1) + (X ^ 5 + X ^ 4 + X + 1) * (X ^ 2 - X) = 1;
        linear_combination (X ^ 7 + X ^ 3) * primeEq

private lemma reduction2 :
    RP (ZMod 2) = fac2x0 * fac2x1 * fac2x2 * fac2x3 * fac2x4 * fac2x5 := by
  rw [rpFormula]
  have hp : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  dsimp only [fac2x0, fac2x1, fac2x2, fac2x3, fac2x4, fac2x5];
  linear_combination
    (-X ^ 29 - 23 * X ^ 28 - 4 * X ^ 27 + 298 * X ^ 26 - 10 * X ^ 25 - 1428 * X ^ 24 +
                                                      8383 * X ^ 23 -
                                                    6746 * X ^ 22 -
                                                  235330 * X ^ 21 +
                                                89463 * X ^ 20 +
                                              1655446 * X ^ 19 -
                                            151800 * X ^ 18 +
                                          5689121 * X ^ 17 +
                                        50404630 * X ^ 16 -
                                      103463941 * X ^ 15 -
                                    723064156 * X ^ 14 +
                                  186061852 * X ^ 13 +
                                1116925327 * X ^ 12 +
                              1665733338 * X ^ 11 +
                            21367090740 * X ^ 10 -
                          1375795829 * X ^ 9 -
                        18783279560 * X ^ 8 -
                      80675507603 * X ^ 7 -
                    556656997753 * X ^ 6 +
                  2518232869480 * X ^ 5 +
                1097477925783 * X ^ 4 -
              10087035071989 * X ^ 3 +
            43449008138865 * X ^ 2 -
          4483569246580 * X +
        454334704376) *
      hp

private noncomputable abbrev fac3x0 : (ZMod 3)[X] :=
  X ^ 10 + X ^ 8 + 2 * X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1

private lemma irrfac3x0 : Irreducible fac3x0 := by
  let G := fac3x0; have D : G.natDegree = 10 := by dsimp [G, fac3x0]; compute_degree!
  have primeEq : (3 : (ZMod 3)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 3) 3, show (3 : ZMod 3) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (3 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 10 + x ^ 8 + 2 * x ^ 7 + x ^ 6 + x ^ 3 + x ^ 2 + 1 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change AdjoinRoot.mk G (X ^ 10 + X ^ 8 + 2 * X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1) = 0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h3 : x ^ 3 = x ^ 3 :=
    calc
      _ = (x) ^ 2 * x := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h9 : x ^ 9 = x ^ 9 :=
    calc
      _ = (x ^ 4) ^ 2 * x := by rw [← h4]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h7 : x ^ 7 = x ^ 7 :=
    calc
      _ = (x ^ 3) ^ 2 * x := by rw [← h3]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h15 : x ^ 15 = 2 * x ^ 9 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 2 + 2 :=
    calc
      _ = (x ^ 7) ^ 2 * x := by rw [← h7]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 - x ^ 3 - 2 * x ^ 2 + 4) * hx +
            (x ^ 9 - x ^ 8 - 3 * x ^ 7 - x ^ 6 - x ^ 3 - x ^ 2 - 2) * hp
  have h30 : x ^ 30 = x ^ 9 + x ^ 7 + 2 * x ^ 6 + x ^ 5 + x ^ 3 + 2 * x :=
    calc
      _ = (2 * x ^ 9 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 2 + 2) ^ 2 := by rw [← h15]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 4 * x ^ 6 - 8 * x ^ 5 + 8 * x ^ 4 + 24 * x ^ 3 + 12 * x ^ 2 - 32 * x -
                68) *
              hx +
            (x ^ 9 + 44 * x ^ 8 + 57 * x ^ 7 + 14 * x ^ 6 - 7 * x ^ 5 + 7 * x ^ 4 +
                      25 * x ^ 3 +
                    20 * x ^ 2 +
                  10 * x +
                24) *
              hp
  have h60 : x ^ 60 = 2 * x ^ 8 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x ^ 2 + x :=
    calc
      _ = (x ^ 9 + x ^ 7 + 2 * x ^ 6 + x ^ 5 + x ^ 3 + 2 * x) ^ 2 := by rw [← h30]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 2 - x + 3) * hx +
            (-x ^ 8 - 2 * x ^ 5 - x ^ 3 - x ^ 2 - 1) * hp
  have h121 :
    x ^ 121 = 2 * x ^ 8 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x + 2 :=
    calc
      _ = (2 * x ^ 8 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x ^ 2 + x) ^ 2 * x := by
        rw [← h60]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 7 - 4 * x ^ 5 + 8 * x ^ 3 + 12 * x ^ 2 + 8 * x - 20) * hx +
            (-12 * x ^ 9 + 2 * x ^ 8 + 15 * x ^ 7 + 6 * x ^ 6 - 4 * x ^ 5 - 6 * x ^ 4 +
                      x ^ 3 +
                    2 * x ^ 2 -
                  3 * x +
                6) *
              hp
  have h243 :
    x ^ 243 = x ^ 9 + 2 * x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x :=
    calc
      _ =
          (2 * x ^ 8 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x + 2) ^
              2 *
            x :=
        by rw [← h121]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 7 + 4 * x ^ 5 + 4 * x ^ 3 + 8 * x ^ 2 + 12 * x) * hx +
            (-3 * x ^ 9 - 6 * x ^ 8 + x ^ 7 + 5 * x ^ 6 - 3 * x ^ 4 - 3 * x ^ 3 - 2 * x ^ 2 -
                3 * x) *
              hp
  have h14 :
    x ^ 14 =
      x ^ 9 + 2 * x ^ 8 + x ^ 7 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x :=
    calc
      _ = (x ^ 7) ^ 2 := by rw [← h7]; ring
      _ = _ := by
        linear_combination (x ^ 4 - x ^ 2 - 2 * x) * hx + (x ^ 9 + x ^ 8 - x ^ 6) * hp
  have h28 :
    x ^ 28 = x ^ 9 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 2 * x :=
    calc
      _ =
          (x ^ 9 + 2 * x ^ 8 + x ^ 7 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 +
              2 * x) ^
            2 :=
        by rw [← h14]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + 4 * x ^ 7 + 5 * x ^ 6 + 2 * x ^ 5 - 3 * x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 +
                  25 * x +
                15) *
              hx +
            (-11 * x ^ 9 - 23 * x ^ 8 - 14 * x ^ 7 - x ^ 6 - 9 * x ^ 4 - 11 * x ^ 3 -
                    8 * x ^ 2 -
                  9 * x -
                5) *
              hp
  have h57 : x ^ 57 = x ^ 9 + 2 * x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x :=
    calc
      _ =
          (x ^ 9 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 2 * x) ^
              2 *
            x :=
        by rw [← h28]; ring
      _ = _ := by
        linear_combination
          (x ^ 9 + 3 * x ^ 7 + 2 * x ^ 6 + 4 * x ^ 5 + 4 * x ^ 4 + 3 * x ^ 3 + 3 * x ^ 2 +
                4 * x) *
              hx +
            (-x ^ 8 - x ^ 7 - 2 * x ^ 5 - 3 * x ^ 4 - x ^ 3 - x ^ 2 - 2 * x) * hp
  have h115 : x ^ 115 = 2 * x ^ 8 + x ^ 7 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 2 :=
    calc
      _ = (x ^ 9 + 2 * x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x) ^ 2 * x := by
        rw [← h57]; ring
      _ = _ := by
        linear_combination
          (x ^ 9 + 4 * x ^ 8 + 5 * x ^ 7 - 7 * x ^ 5 - 4 * x ^ 4 + 13 * x ^ 3 + 23 * x ^ 2 +
                  6 * x -
                42) *
              hx +
            (-21 * x ^ 9 + 4 * x ^ 8 + 29 * x ^ 7 + 13 * x ^ 6 - 10 * x ^ 5 - 9 * x ^ 4 +
                      9 * x ^ 3 +
                    6 * x ^ 2 -
                  2 * x +
                14) *
              hp
  have h230 :
    x ^ 230 = 2 * x ^ 9 + 2 * x ^ 7 + x ^ 6 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 2 :=
    calc
      _ = (2 * x ^ 8 + x ^ 7 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 2) ^ 2 := by
        rw [← h115];
        ring
      _ = _ := by
        linear_combination
          (4 * x ^ 6 + 4 * x ^ 5 + 5 * x ^ 4 - 4 * x ^ 3 - 3 * x ^ 2 - 2 * x + 19) * hx +
            (4 * x ^ 9 - 4 * x ^ 8 - 15 * x ^ 7 - 7 * x ^ 6 + x ^ 5 - 5 * x ^ 3 - 6 * x ^ 2 -
                7) *
              hp
  have h461 : x ^ 461 = x ^ 7 + 2 * x ^ 5 + x ^ 3 + 2 * x + 2 :=
    calc
      _ =
          (2 * x ^ 9 + 2 * x ^ 7 + x ^ 6 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 2) ^ 2 *
            x :=
        by rw [← h230]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 + 4 * x ^ 7 - 4 * x ^ 6 - 4 * x ^ 5 + 4 * x ^ 4 + 17 * x ^ 3 +
                    16 * x ^ 2 -
                  7 * x -
                38) *
              hx +
            (-11 * x ^ 9 + 20 * x ^ 8 + 30 * x ^ 7 + 11 * x ^ 6 - 5 * x ^ 5 + x ^ 4 +
                      13 * x ^ 3 +
                    10 * x ^ 2 +
                  3 * x +
                12) *
              hp
  have h922 :
    x ^ 922 = 2 * x ^ 9 + x ^ 8 + x ^ 7 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x ^ 2 + x + 2 :=
    calc
      _ = (x ^ 7 + 2 * x ^ 5 + x ^ 3 + 2 * x + 2) ^ 2 := by rw [← h461]; ring
      _ = _ := by
        linear_combination
          (x ^ 4 + 3 * x ^ 2 - 2 * x + 2) * hx +
            (-2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 6 + x ^ 5 + x ^ 3 - x ^ 2 + 3 * x) * hp
  have h1845 :
    x ^ 1845 = 2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x :=
    calc
      _ =
          (2 * x ^ 9 + x ^ 8 + x ^ 7 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x ^ 2 + x + 2) ^
              2 *
            x :=
        by rw [← h922]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 + 4 * x ^ 8 + x ^ 7 - 10 * x ^ 6 - 4 * x ^ 5 + 16 * x ^ 4 + 35 * x ^ 3 +
                    12 * x ^ 2 -
                  57 * x -
                81) *
              hx +
            (5 * x ^ 9 + 69 * x ^ 8 + 73 * x ^ 7 + 18 * x ^ 6 - 10 * x ^ 5 + 12 * x ^ 4 +
                      37 * x ^ 3 +
                    24 * x ^ 2 +
                  20 * x +
                27) *
              hp
  have h3690 : x ^ 3690 = x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x ^ 2 + 1 :=
    calc
      _ = (2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x) ^ 2 := by
        rw [← h1845]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 + 8 * x ^ 7 - 8 * x ^ 5 - 8 * x ^ 4 + 8 * x ^ 3 + 36 * x ^ 2 + 24 * x -
                43) *
              hx +
            (-34 * x ^ 9 - 10 * x ^ 8 + 26 * x ^ 7 + 16 * x ^ 6 - 11 * x ^ 5 - 17 * x ^ 4 +
                      4 * x ^ 3 +
                    2 * x ^ 2 -
                  8 * x +
                14) *
              hp
  have h7381 :
    x ^ 7381 =
      2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 :=
    calc
      _ = (x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x ^ 2 + 1) ^ 2 * x := by rw [← h3690]; ring
      _ = _ := by
        linear_combination (x + 4) * hx + (x ^ 9 + 2 * x ^ 5 - x ^ 3 - 2 * x ^ 2 - 2) * hp
  have h14762 : x ^ 14762 = 2 :=
    calc
      _ =
          (2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 +
              2) ^
            2 :=
        by rw [← h7381]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 + 8 * x ^ 7 - 8 * x ^ 5 - 4 * x ^ 4 + 12 * x ^ 3 + 36 * x ^ 2 + 24 * x -
                52) *
              hx +
            (-32 * x ^ 9 - x ^ 8 + 32 * x ^ 7 + 20 * x ^ 6 - 8 * x ^ 5 - 16 * x ^ 4 +
                      8 * x ^ 3 +
                    8 * x ^ 2 -
                  8 * x +
                18) *
              hp
  have h29524 : x ^ 29524 = 1 :=
    calc
      _ = (2 : AdjoinRoot G) ^ 2 := by rw [← h14762]; ring
      _ = _ := by linear_combination (0) * hx + (1) * hp
  have h59049 : x ^ 59049 = x :=
    calc
      _ = (1) ^ 2 * x := by rw [← h29524]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h59049
  · intro m hm ne;
    have cases : m = 1 ∨ m = 2 ∨ m = 5 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 10);
      have le := Nat.le_of_dvd (by decide : 0 < 10) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl | rfl | rfl
    · apply copCong (b := (X ^ 3 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 3 - x) - (x ^ 3 - x) = 0; rw [h3]; ring
      · refine ⟨X ^ 2 + 1, 2 * X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 2 + 2 * X, ?_⟩;
        change
          (X ^ 2 + 1) * (X ^ 10 + X ^ 8 + 2 * X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1) +
              (2 * X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 2 + 2 * X) * (X ^ 3 - X) =
            1;
        linear_combination (X ^ 12 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 4) * primeEq
    · apply copCong (b := (X ^ 9 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 9 - x) - (x ^ 9 - x) = 0; rw [h9]; ring
      · refine
          ⟨X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + X ^ 2 + X + 1,
            2 * X ^ 9 + 2 * X ^ 6 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1, ?_⟩;
        change
          (X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + X ^ 2 + X + 1) *
                (X ^ 10 + X ^ 8 + 2 * X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1) +
              (2 * X ^ 9 + 2 * X ^ 6 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1) * (X ^ 9 - X) =
            1;
        linear_combination
          (X ^ 18 + X ^ 16 + 2 * X ^ 15 + X ^ 14 + 2 * X ^ 13 + 3 * X ^ 12 + 2 * X ^ 11 +
                        X ^ 10 +
                      2 * X ^ 9 +
                    3 * X ^ 8 +
                  X ^ 7 +
                X ^ 6 +
              X ^ 5) *
            primeEq
    · apply copCong (b := (X ^ 9 + 2 * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X];
        change
          (x ^ 243 - x) -
              (x ^ 9 + 2 * x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2) =
            0;
        rw [h243]; ring
      · refine
          ⟨2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 1,
            X ^ 9 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1,
            ?_⟩;
        change
          (2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 1) *
                (X ^ 10 + X ^ 8 + 2 * X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1) +
              (X ^ 9 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X +
                  1) *
                (X ^ 9 + 2 * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2) =
            1;
        linear_combination
          (X ^ 18 + X ^ 17 + 2 * X ^ 16 + 4 * X ^ 15 + 5 * X ^ 14 + 6 * X ^ 13 + 6 * X ^ 12 +
                                7 * X ^ 11 +
                              7 * X ^ 10 +
                            7 * X ^ 9 +
                          7 * X ^ 8 +
                        6 * X ^ 7 +
                      5 * X ^ 6 +
                    4 * X ^ 5 +
                  3 * X ^ 4 +
                3 * X ^ 3 +
              X ^ 2) *
            primeEq

private noncomputable abbrev fac3x1 : (ZMod 3)[X] :=
  X ^ 10 + X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2

private lemma irrfac3x1 : Irreducible fac3x1 := by
  let G := fac3x1; have D : G.natDegree = 10 := by dsimp [G, fac3x1]; compute_degree!
  have primeEq : (3 : (ZMod 3)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 3) 3, show (3 : ZMod 3) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (3 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 10 + x ^ 9 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + 2 * x + 2 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change
      AdjoinRoot.mk G (X ^ 10 + X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2) =
        0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h3 : x ^ 3 = x ^ 3 :=
    calc
      _ = (x) ^ 2 * x := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h9 : x ^ 9 = x ^ 9 :=
    calc
      _ = (x ^ 4) ^ 2 * x := by rw [← h4]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h7 : x ^ 7 = x ^ 7 :=
    calc
      _ = (x ^ 3) ^ 2 * x := by rw [← h3]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h15 : x ^ 15 = x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 2 :=
    calc
      _ = (x ^ 7) ^ 2 * x := by rw [← h7]; ring
      _ = _ := by
        linear_combination (x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2) * hx + (-x ^ 9 - x ^ 6) * hp
  have h30 :
    x ^ 30 =
      2 * x ^ 9 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 2 * x :=
    calc
      _ = (x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 2) ^ 2 := by rw [← h15]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + x ^ 7 + 4 * x ^ 5 + x ^ 4 - x ^ 3 + 2 * x ^ 2 - x) * hx +
            (-4 * x ^ 9 - x ^ 8 - 4 * x ^ 6 - 4 * x ^ 5 + x ^ 4 - x ^ 3 - x ^ 2) * hp
  have h60 : x ^ 60 = 2 * x ^ 6 + x ^ 4 + x ^ 3 + 2 * x ^ 2 + 2 * x :=
    calc
      _ =
          (2 * x ^ 9 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 +
              2 * x) ^
            2 :=
        by rw [← h30]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 4 * x ^ 7 + 12 * x ^ 6 - 4 * x ^ 5 + 12 * x ^ 4 + 4 * x ^ 3 -
                    4 * x ^ 2 +
                  20 * x -
                24) *
              hx +
            (4 * x ^ 9 - 12 * x ^ 7 + x ^ 6 - 6 * x ^ 5 + 9 * x ^ 3 - 10 * x ^ 2 + 2 * x +
                16) *
              hp
  have h121 : x ^ 121 = x ^ 8 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 3 + x ^ 2 + x + 2 :=
    calc
      _ = (2 * x ^ 6 + x ^ 4 + x ^ 3 + 2 * x ^ 2 + 2 * x) ^ 2 * x := by rw [← h60]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 3 - 4 * x ^ 2 + 8 * x - 4) * hx +
            (3 * x ^ 9 + 3 * x ^ 8 - 3 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 3 - 3 * x ^ 2 - 3 * x +
                2) *
              hp
  have h243 : x ^ 243 = 2 * x ^ 8 + x ^ 7 + x ^ 6 + 2 * x ^ 5 + x ^ 2 + 2 :=
    calc
      _ = (x ^ 8 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 3 + x ^ 2 + x + 2) ^ 2 * x := by
        rw [← h121]; ring
      _ = _ := by
        linear_combination
          (x ^ 7 + 3 * x ^ 6 + 5 * x ^ 5 + 3 * x ^ 4 - 1) * hx +
            (-x ^ 9 - x ^ 8 - 4 * x ^ 6 - 4 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x) *
              hp
  have h14 : x ^ 14 = x ^ 8 + x ^ 7 + 2 * x ^ 5 + x ^ 4 + 2 * x :=
    calc
      _ = (x ^ 7) ^ 2 := by rw [← h7]; ring
      _ = _ := by linear_combination (x ^ 4 - x ^ 3 + x ^ 2 - x) * hx + (-x ^ 8 - x ^ 5) * hp
  have h28 : x ^ 28 = 2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 7 + x ^ 5 + x ^ 4 + x ^ 2 + x + 2 :=
    calc
      _ = (x ^ 8 + x ^ 7 + 2 * x ^ 5 + x ^ 4 + 2 * x) ^ 2 := by rw [← h14]; ring
      _ = _ := by
        linear_combination
          (x ^ 6 + x ^ 5 + 4 * x ^ 3 + x ^ 2 - x + 2) * hx +
            (-x ^ 9 - x ^ 8 - 4 * x ^ 7 - x ^ 6 - 4 * x ^ 4 - 4 * x ^ 3 + x ^ 2 - x - 2) * hp
  have h57 : x ^ 57 = 2 * x ^ 8 + 2 * x ^ 7 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 1 :=
    calc
      _ = (2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 7 + x ^ 5 + x ^ 4 + x ^ 2 + x + 2) ^ 2 * x := by
        rw [← h28]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 + 4 * x ^ 8 + 8 * x ^ 7 + 4 * x ^ 5 - 4 * x ^ 4 - 8 * x ^ 3 - 4 * x ^ 2 -
                  11 * x +
                13) *
              hx +
            (-4 * x ^ 9 + 7 * x ^ 7 + 4 * x ^ 6 + 6 * x ^ 5 + 3 * x ^ 4 + 5 * x ^ 3 +
                  11 * x ^ 2 -
                9) *
              hp
  have h115 :
    x ^ 115 = x ^ 9 + 2 * x ^ 8 + x ^ 6 + 2 * x ^ 5 + x ^ 3 + 2 * x ^ 2 + 2 * x + 2 :=
    calc
      _ = (2 * x ^ 8 + 2 * x ^ 7 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 1) ^ 2 * x := by
        rw [← h57];
        ring
      _ = _ := by
        linear_combination
          (4 * x ^ 7 + 4 * x ^ 6 + 4 * x ^ 3 - 4 * x - 4) * hx +
            (x ^ 9 - 2 * x ^ 8 - 5 * x ^ 7 - x ^ 6 + 5 * x ^ 5 + 2 * x ^ 4 - x ^ 3 +
                    2 * x ^ 2 +
                  5 * x +
                2) *
              hp
  have h230 : x ^ 230 = 2 * x ^ 9 + x ^ 8 + 2 * x ^ 7 + 2 * x ^ 4 + 1 :=
    calc
      _ = (x ^ 9 + 2 * x ^ 8 + x ^ 6 + 2 * x ^ 5 + x ^ 3 + 2 * x ^ 2 + 2 * x + 2) ^ 2 := by
        rw [← h115]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + 3 * x ^ 7 + x ^ 6 + x ^ 5 + 6 * x ^ 4 - 2 * x ^ 3 - x ^ 2 + 4 * x) * hx +
            (x ^ 9 - x ^ 8 - x ^ 7 + 3 * x ^ 6 - 3 * x ^ 5 - 2 * x ^ 4 + 6 * x ^ 3 +
                  2 * x ^ 2 +
                1) *
              hp
  have h461 : x ^ 461 = x ^ 9 + x ^ 8 + 2 * x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + 2 :=
    calc
      _ = (2 * x ^ 9 + x ^ 8 + 2 * x ^ 7 + 2 * x ^ 4 + 1) ^ 2 * x := by rw [← h230]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 + 9 * x ^ 7 - 5 * x ^ 6 + 5 * x ^ 5 - x ^ 4 - 12 * x ^ 3 + 12 * x ^ 2 -
                  30 * x +
                23) *
              hx +
            (-6 * x ^ 9 - 6 * x ^ 8 + 11 * x ^ 7 - 2 * x ^ 6 + 7 * x ^ 5 + 3 * x ^ 4 -
                      8 * x ^ 3 +
                    12 * x ^ 2 +
                  5 * x -
                16) *
              hp
  have h922 : x ^ 922 = x ^ 8 + x ^ 7 + x ^ 5 + x ^ 3 + x + 2 :=
    calc
      _ = (x ^ 9 + x ^ 8 + 2 * x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + 2) ^ 2 := by rw [← h461]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + x ^ 7 + 4 * x ^ 6 + 2 * x ^ 5 + 3 * x ^ 4 + x ^ 3 - 3 * x ^ 2 - 8) * hx +
            (-2 * x ^ 8 - x ^ 7 + 2 * x ^ 6 + 4 * x ^ 4 + 5 * x ^ 3 + 2 * x ^ 2 + 5 * x + 6) *
              hp
  have h1845 :
    x ^ 1845 = 2 * x ^ 9 + x ^ 8 + 2 * x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 2 + x + 1 :=
    calc
      _ = (x ^ 8 + x ^ 7 + x ^ 5 + x ^ 3 + x + 2) ^ 2 * x := by rw [← h922]; ring
      _ = _ := by
        linear_combination
          (x ^ 7 + x ^ 6 + 2 * x ^ 4 - x ^ 3 + x ^ 2 - x - 2) * hx +
            (2 * x ^ 9 - x ^ 8 - x ^ 7 + x ^ 6 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 3 * x + 1) * hp
  have h3690 : x ^ 3690 = x ^ 9 + x ^ 8 + 2 * x ^ 7 + x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x :=
    calc
      _ = (2 * x ^ 9 + x ^ 8 + 2 * x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 2 + x + 1) ^ 2 := by
        rw [← h1845]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 + 9 * x ^ 6 - x ^ 5 + 7 * x ^ 4 - x ^ 3 - 9 * x ^ 2 + 7 * x - 22) * hx +
            (4 * x ^ 9 - x ^ 8 - 5 * x ^ 7 + 8 * x ^ 6 + 3 * x ^ 5 + 9 * x ^ 4 + 14 * x ^ 3 +
                    2 * x ^ 2 +
                  10 * x +
                15) *
              hp
  have h7381 : x ^ 7381 = 2 * x ^ 9 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 2 + 2 * x + 1 :=
    calc
      _ = (x ^ 9 + x ^ 8 + 2 * x ^ 7 + x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x) ^ 2 * x := by
        rw [← h3690]; ring
      _ = _ := by
        linear_combination
          (x ^ 9 + x ^ 8 + 4 * x ^ 7 + 3 * x ^ 5 - 3 * x ^ 4 + 2 * x ^ 3 + x ^ 2 + x + 1) *
              hx +
            (-x ^ 9 - 2 * x ^ 8 - 2 * x ^ 7 - 2 * x ^ 6 + x ^ 5 + x ^ 4 - x ^ 3 - 2 * x ^ 2 -
                  2 * x -
                1) *
              hp
  have h14762 :
    x ^ 14762 = 2 * x ^ 9 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 2 + 2 * x + 2 :=
    calc
      _ = (2 * x ^ 9 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 2 + 2 * x + 1) ^ 2 := by
        rw [← h7381]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 4 * x ^ 7 + 8 * x ^ 6 + 5 * x ^ 4 - x ^ 3 - 3 * x ^ 2 + 15 * x - 20) *
              hx +
            (2 * x ^ 9 + 2 * x ^ 8 - 2 * x ^ 7 + 2 * x ^ 6 - 5 * x ^ 5 + 7 * x ^ 4 +
                      12 * x ^ 3 -
                    6 * x ^ 2 +
                  4 * x +
                13) *
              hp
  have h29524 : x ^ 29524 = 2 :=
    calc
      _ = (2 * x ^ 9 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 2 + 2 * x + 2) ^ 2 := by
        rw [← h14762]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 4 * x ^ 7 + 8 * x ^ 6 + 5 * x ^ 4 - x ^ 3 - 3 * x ^ 2 + 15 * x - 20) *
              hx +
            (4 * x ^ 9 + 2 * x ^ 8 - x ^ 7 + 4 * x ^ 6 - 3 * x ^ 5 + 7 * x ^ 4 + 12 * x ^ 3 -
                    4 * x ^ 2 +
                  6 * x +
                14) *
              hp
  have h59049 : x ^ 59049 = x :=
    calc
      _ = (2) ^ 2 * x := by rw [← h29524]; ring
      _ = _ := by linear_combination (0) * hx + (x) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h59049
  · intro m hm ne;
    have cases : m = 1 ∨ m = 2 ∨ m = 5 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 10);
      have le := Nat.le_of_dvd (by decide : 0 < 10) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl | rfl | rfl
    · apply copCong (b := (X ^ 3 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 3 - x) - (x ^ 3 - x) = 0; rw [h3]; ring
      · refine ⟨X ^ 2 + 2 * X + 2, 2 * X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + 2, ?_⟩;
        change
          (X ^ 2 + 2 * X + 2) *
                (X ^ 10 + X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2) +
              (2 * X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + 2) * (X ^ 3 - X) =
            1;
        linear_combination
          (X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 +
                    2 * X ^ 3 +
                  2 * X ^ 2 +
                2 * X +
              1) *
            primeEq
    · apply copCong (b := (X ^ 9 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 9 - x) - (x ^ 9 - x) = 0; rw [h9]; ring
      · refine
          ⟨X ^ 7 + X ^ 6 + 2 * X ^ 4 + X ^ 2 + X + 2,
            2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 2 + X, ?_⟩;
        change
          (X ^ 7 + X ^ 6 + 2 * X ^ 4 + X ^ 2 + X + 2) *
                (X ^ 10 + X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2) +
              (2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 2 + X) * (X ^ 9 - X) =
            1;
        linear_combination
          (X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + 2 * X ^ 11 + 3 * X ^ 10 +
                                X ^ 9 +
                              2 * X ^ 8 +
                            2 * X ^ 7 +
                          2 * X ^ 6 +
                        3 * X ^ 5 +
                      3 * X ^ 4 +
                    X ^ 3 +
                  X ^ 2 +
                2 * X +
              1) *
            primeEq
    · apply copCong (b := (2 * X ^ 8 + X ^ 7 + X ^ 6 + 2 * X ^ 5 + X ^ 2 - X + 2))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X];
        change (x ^ 243 - x) - (2 * x ^ 8 + x ^ 7 + x ^ 6 + 2 * x ^ 5 + x ^ 2 - x + 2) = 0;
        rw [h243]; ring
      · refine
          ⟨2 * X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + X,
            2 * X ^ 9 + 2 * X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 2, ?_⟩;
        change
          (2 * X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + X) *
                (X ^ 10 + X ^ 9 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X + 2) +
              (2 * X ^ 9 + 2 * X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 2) *
                (2 * X ^ 8 + X ^ 7 + X ^ 6 + 2 * X ^ 5 + X ^ 2 - X + 2) =
            1;
        linear_combination
          (2 * X ^ 17 + 3 * X ^ 16 + 2 * X ^ 15 + 3 * X ^ 14 + 3 * X ^ 13 + 2 * X ^ 12 +
                                  4 * X ^ 11 +
                                4 * X ^ 10 +
                              4 * X ^ 9 +
                            7 * X ^ 8 +
                          5 * X ^ 7 +
                        3 * X ^ 6 +
                      4 * X ^ 5 +
                    3 * X ^ 4 +
                  X ^ 3 +
                2 * X ^ 2 +
              1) *
            primeEq

private noncomputable abbrev fac3x2 : (ZMod 3)[X] :=
  X ^ 10 + 2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 2

private lemma irrfac3x2 : Irreducible fac3x2 := by
  let G := fac3x2; have D : G.natDegree = 10 := by dsimp [G, fac3x2]; compute_degree!
  have primeEq : (3 : (ZMod 3)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 3) 3, show (3 : ZMod 3) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (3 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 10 + 2 * x ^ 9 + x ^ 7 + x ^ 6 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x + 2 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change
      AdjoinRoot.mk G
          (X ^ 10 + 2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 2) =
        0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h3 : x ^ 3 = x ^ 3 :=
    calc
      _ = (x) ^ 2 * x := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h9 : x ^ 9 = x ^ 9 :=
    calc
      _ = (x ^ 4) ^ 2 * x := by rw [← h4]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h7 : x ^ 7 = x ^ 7 :=
    calc
      _ = (x ^ 3) ^ 2 * x := by rw [← h3]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h15 : x ^ 15 = 2 * x ^ 9 + x ^ 8 + 2 * x ^ 7 + 2 * x ^ 4 + x ^ 2 + 2 :=
    calc
      _ = (x ^ 7) ^ 2 * x := by rw [← h7]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 - 2 * x ^ 4 + 4 * x ^ 3 - 9 * x ^ 2 + 19 * x - 40) * hx +
            (27 * x ^ 9 - 3 * x ^ 8 + 5 * x ^ 7 + 16 * x ^ 6 - 6 * x ^ 5 + 12 * x ^ 4 +
                      30 * x ^ 3 -
                    7 * x ^ 2 +
                  14 * x +
                26) *
              hp
  have h30 : x ^ 30 = x ^ 9 + 2 * x ^ 8 + 2 * x ^ 7 + x ^ 5 + 2 * x ^ 3 + 2 * x :=
    calc
      _ = (2 * x ^ 9 + x ^ 8 + 2 * x ^ 7 + 2 * x ^ 4 + x ^ 2 + 2) ^ 2 := by rw [← h15]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 4 * x ^ 7 + 17 * x ^ 6 - 34 * x ^ 5 + 72 * x ^ 4 - 149 * x ^ 3 +
                    311 * x ^ 2 -
                  648 * x +
                1349) *
              hx +
            (-941 * x ^ 9 + 89 * x ^ 8 - 189 * x ^ 7 - 545 * x ^ 6 + 199 * x ^ 5 -
                        413 * x ^ 4 -
                      1008 * x ^ 3 +
                    226 * x ^ 2 -
                  468 * x -
                898) *
              hp
  have h60 : x ^ 60 = x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 + x :=
    calc
      _ = (x ^ 9 + 2 * x ^ 8 + 2 * x ^ 7 + x ^ 5 + 2 * x ^ 3 + 2 * x) ^ 2 := by
        rw [← h30];
        ring
      _ = _ := by
        linear_combination
          (x ^ 8 + 2 * x ^ 7 + 4 * x ^ 6 - x ^ 5 + 5 * x ^ 4 - 12 * x ^ 3 + 27 * x ^ 2 -
                  56 * x +
                120) *
              hx +
            (-85 * x ^ 9 + 9 * x ^ 8 - 21 * x ^ 7 - 50 * x ^ 6 + 16 * x ^ 5 - 36 * x ^ 4 -
                      90 * x ^ 3 +
                    20 * x ^ 2 -
                  43 * x -
                80) *
              hp
  have h121 : x ^ 121 = 2 * x ^ 9 + x ^ 5 + x ^ 4 + 2 * x ^ 3 :=
    calc
      _ = (x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 + x) ^ 2 * x := by
        rw [← h60]; ring
      _ = _ := by
        linear_combination
          (x ^ 5 + 2 * x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 + 3 * x) * hx +
            (x ^ 9 - x ^ 7 - 4 * x ^ 6 - 5 * x ^ 5 - 5 * x ^ 4 - 5 * x ^ 3 - 4 * x ^ 2 -
                2 * x) *
              hp
  have h243 : x ^ 243 = 2 * x ^ 6 + x ^ 4 :=
    calc
      _ = (2 * x ^ 9 + x ^ 5 + x ^ 4 + 2 * x ^ 3) ^ 2 * x := by rw [← h121]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 - 8 * x ^ 8 + 16 * x ^ 7 - 36 * x ^ 6 + 80 * x ^ 5 - 164 * x ^ 4 +
                      348 * x ^ 3 -
                    732 * x ^ 2 +
                  1533 * x -
                3216) *
              hx +
            (2247 * x ^ 9 - 215 * x ^ 8 + 453 * x ^ 7 + 1298 * x ^ 6 - 478 * x ^ 5 +
                        999 * x ^ 4 +
                      2400 * x ^ 3 -
                    534 * x ^ 2 +
                  1122 * x +
                2144) *
              hp
  have h14 : x ^ 14 = 2 * x ^ 9 + x ^ 7 + x ^ 6 + 2 * x ^ 5 + x ^ 2 + x + 1 :=
    calc
      _ = (x ^ 7) ^ 2 := by rw [← h7]; ring
      _ = _ := by
        linear_combination
          (x ^ 4 - 2 * x ^ 3 + 4 * x ^ 2 - 9 * x + 19) * hx +
            (-14 * x ^ 9 + x ^ 8 - 3 * x ^ 7 - 8 * x ^ 6 + 2 * x ^ 5 - 6 * x ^ 4 -
                      14 * x ^ 3 +
                    3 * x ^ 2 -
                  7 * x -
                13) *
              hp
  have h28 :
    x ^ 28 = 2 * x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1 :=
    calc
      _ = (2 * x ^ 9 + x ^ 7 + x ^ 6 + 2 * x ^ 5 + x ^ 2 + x + 1) ^ 2 := by rw [← h14]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 8 * x ^ 7 + 20 * x ^ 6 - 40 * x ^ 5 + 93 * x ^ 4 - 196 * x ^ 3 +
                    409 * x ^ 2 -
                  855 * x +
                1797) *
              hx +
            (-1257 * x ^ 9 + 117 * x ^ 8 - 251 * x ^ 7 - 726 * x ^ 6 + 263 * x ^ 5 -
                        559 * x ^ 4 -
                      1340 * x ^ 3 +
                    298 * x ^ 2 -
                  628 * x -
                1198) *
              hp
  have h57 : x ^ 57 = x ^ 9 + 2 * x ^ 7 + x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x + 2 :=
    calc
      _ =
          (2 * x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1) ^ 2 *
            x :=
        by rw [← h28]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 - 4 * x ^ 8 + 13 * x ^ 7 - 24 * x ^ 6 + 55 * x ^ 5 - 115 * x ^ 4 +
                      244 * x ^ 3 -
                    509 * x ^ 2 +
                  1075 * x -
                2251) *
              hx +
            (1572 * x ^ 9 - 152 * x ^ 8 + 316 * x ^ 7 + 908 * x ^ 6 - 335 * x ^ 5 +
                        700 * x ^ 4 +
                      1679 * x ^ 3 -
                    376 * x ^ 2 +
                  784 * x +
                1500) *
              hp
  have h115 : x ^ 115 = 2 * x ^ 9 + x ^ 5 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 2 :=
    calc
      _ = (x ^ 9 + 2 * x ^ 7 + x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3 + x + 2) ^ 2 * x := by
        rw [← h57]; ring
      _ = _ := by
        linear_combination
          (x ^ 9 - 2 * x ^ 8 + 8 * x ^ 7 - 15 * x ^ 6 + 39 * x ^ 5 - 76 * x ^ 4 +
                      168 * x ^ 3 -
                    346 * x ^ 2 +
                  731 * x -
                1528) *
              hx +
            (1066 * x ^ 9 - 103 * x ^ 8 + 212 * x ^ 7 + 616 * x ^ 6 - 229 * x ^ 5 +
                        471 * x ^ 4 +
                      1137 * x ^ 3 -
                    256 * x ^ 2 +
                  532 * x +
                1018) *
              hp
  have h230 : x ^ 230 = x ^ 8 + x ^ 7 + x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 2 + 2 * x + 2 :=
    calc
      _ = (2 * x ^ 9 + x ^ 5 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 2) ^ 2 := by
        rw [← h115]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 8 * x ^ 7 + 16 * x ^ 6 - 36 * x ^ 5 + 80 * x ^ 4 - 164 * x ^ 3 +
                    348 * x ^ 2 -
                  724 * x +
                1525) *
              hx +
            (-1064 * x ^ 9 + 100 * x ^ 8 - 214 * x ^ 7 - 614 * x ^ 6 + 226 * x ^ 5 -
                        473 * x ^ 4 -
                      1134 * x ^ 3 +
                    254 * x ^ 2 -
                  532 * x -
                1016) *
              hp
  have h461 : x ^ 461 = 2 * x ^ 9 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x + 2 :=
    calc
      _ = (x ^ 8 + x ^ 7 + x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 2 + 2 * x + 2) ^ 2 * x := by
        rw [← h230]; ring
      _ = _ := by
        linear_combination
          (x ^ 7 + 3 * x ^ 5 - x ^ 4 + 8 * x ^ 3 - 13 * x ^ 2 + 32 * x - 61) * hx +
            (44 * x ^ 9 - 3 * x ^ 8 + 9 * x ^ 7 + 25 * x ^ 6 - 12 * x ^ 5 + 17 * x ^ 4 +
                      48 * x ^ 3 -
                    10 * x ^ 2 +
                  20 * x +
                40) *
              hp
  have h922 : x ^ 922 = 2 * x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + x ^ 3 + 2 * x ^ 2 + x :=
    calc
      _ = (2 * x ^ 9 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x + 2) ^ 2 := by
        rw [← h461]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 - 8 * x ^ 7 + 24 * x ^ 6 - 44 * x ^ 5 + 104 * x ^ 4 - 212 * x ^ 3 +
                    448 * x ^ 2 -
                  936 * x +
                1964) *
              hx +
            (-1374 * x ^ 9 + 128 * x ^ 8 - 276 * x ^ 7 - 794 * x ^ 6 + 289 * x ^ 5 -
                        612 * x ^ 4 -
                      1467 * x ^ 3 +
                    326 * x ^ 2 -
                  683 * x -
                1308) *
              hp
  have h1845 :
    x ^ 1845 =
      2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 3 +
            2 * x ^ 2 +
          x +
        2 :=
    calc
      _ = (2 * x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + x ^ 3 + 2 * x ^ 2 + x) ^ 2 * x := by
        rw [← h922]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 9 - 4 * x ^ 8 + 9 * x ^ 7 - 14 * x ^ 6 + 36 * x ^ 5 - 75 * x ^ 4 +
                      155 * x ^ 3 -
                    318 * x ^ 2 +
                  674 * x -
                1420) *
              hx +
            (989 * x ^ 9 - 94 * x ^ 8 + 199 * x ^ 7 + 568 * x ^ 6 - 210 * x ^ 5 +
                        445 * x ^ 4 +
                      1055 * x ^ 3 -
                    238 * x ^ 2 +
                  497 * x +
                946) *
              hp
  have h3690 : x ^ 3690 = x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x :=
    calc
      _ =
          (2 * x ^ 9 + 2 * x ^ 8 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 3 +
                  2 * x ^ 2 +
                x +
              2) ^
            2 :=
        by rw [← h1845]; ring
      _ = _ := by
        linear_combination
          (4 * x ^ 8 + 12 * x ^ 6 - 12 * x ^ 5 + 40 * x ^ 4 - 72 * x ^ 3 + 160 * x ^ 2 -
                  328 * x +
                692) *
              hx +
            (-483 * x ^ 9 + 44 * x ^ 8 - 100 * x ^ 7 - 283 * x ^ 6 + 99 * x ^ 5 -
                        218 * x ^ 4 -
                      516 * x ^ 3 +
                    115 * x ^ 2 -
                  242 * x -
                460) *
              hp
  have h7381 : x ^ 7381 = x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 2 :=
    calc
      _ = (x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x) ^ 2 * x := by rw [← h3690]; ring
      _ = _ := by
        linear_combination
          (x ^ 9 + x ^ 7 - x ^ 6 + 5 * x ^ 5 - 5 * x ^ 4 + 13 * x ^ 3 - 30 * x ^ 2 + 67 * x -
                136) *
              hx +
            (94 * x ^ 9 - 12 * x ^ 8 + 19 * x ^ 7 + 56 * x ^ 6 - 25 * x ^ 5 + 40 * x ^ 4 +
                      103 * x ^ 3 -
                    25 * x ^ 2 +
                  46 * x +
                90) *
              hp
  have h14762 : x ^ 14762 = x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 :=
    calc
      _ = (x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + 2) ^ 2 := by
        rw [← h7381]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + x ^ 6 + x ^ 5 + 3 * x ^ 4 - x ^ 3 + 8 * x ^ 2 - 14 * x + 35) * hx +
            (-24 * x ^ 9 + 3 * x ^ 8 - 7 * x ^ 7 - 14 * x ^ 6 + 3 * x ^ 5 - 13 * x ^ 4 -
                      27 * x ^ 3 +
                    5 * x ^ 2 -
                  14 * x -
                22) *
              hp
  have h29524 : x ^ 29524 = 2 :=
    calc
      _ = (x ^ 9 + x ^ 8 + 2 * x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2) ^ 2 := by
        rw [← h14762]; ring
      _ = _ := by
        linear_combination
          (x ^ 8 + x ^ 6 + x ^ 5 + 3 * x ^ 4 - x ^ 3 + 8 * x ^ 2 - 14 * x + 35) * hx +
            (-25 * x ^ 9 + 2 * x ^ 8 - 7 * x ^ 7 - 16 * x ^ 6 + 2 * x ^ 5 - 15 * x ^ 4 -
                      28 * x ^ 3 +
                    4 * x ^ 2 -
                  14 * x -
                24) *
              hp
  have h59049 : x ^ 59049 = x :=
    calc
      _ = (2) ^ 2 * x := by rw [← h29524]; ring
      _ = _ := by linear_combination (0) * hx + (x) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h59049
  · intro m hm ne;
    have cases : m = 1 ∨ m = 2 ∨ m = 5 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 10);
      have le := Nat.le_of_dvd (by decide : 0 < 10) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl | rfl | rfl
    · apply copCong (b := (X ^ 3 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 3 - x) - (x ^ 3 - x) = 0; rw [h3]; ring
      · refine ⟨X ^ 2 + X + 2, 2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 5 + X ^ 4 + X ^ 3 + X, ?_⟩;
        change
          (X ^ 2 + X + 2) *
                (X ^ 10 + 2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 2) +
              (2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 5 + X ^ 4 + X ^ 3 + X) * (X ^ 3 - X) =
            1;
        linear_combination
          (X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 +
                    2 * X ^ 3 +
                  X ^ 2 +
                2 * X +
              1) *
            primeEq
    · apply copCong (b := (X ^ 9 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 9 - x) - (x ^ 9 - x) = 0; rw [h9]; ring
      · refine
          ⟨2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 2,
            X ^ 9 + X ^ 8 + 2 * X ^ 7 + 2 * X ^ 5 + 2 * X ^ 4, ?_⟩;
        change
          (2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 2) *
                (X ^ 10 + 2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 2) +
              (X ^ 9 + X ^ 8 + 2 * X ^ 7 + 2 * X ^ 5 + 2 * X ^ 4) * (X ^ 9 - X) =
            1;
        linear_combination
          (X ^ 18 + 2 * X ^ 17 + 2 * X ^ 16 + 2 * X ^ 15 + 2 * X ^ 14 + 3 * X ^ 13 +
                                      4 * X ^ 12 +
                                    4 * X ^ 11 +
                                  4 * X ^ 10 +
                                5 * X ^ 9 +
                              3 * X ^ 8 +
                            5 * X ^ 7 +
                          4 * X ^ 6 +
                        2 * X ^ 5 +
                      4 * X ^ 4 +
                    4 * X ^ 3 +
                  2 * X ^ 2 +
                2 * X +
              1) *
            primeEq
    · apply copCong (b := (2 * X ^ 6 + X ^ 4 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X];
        change (x ^ 243 - x) - (2 * x ^ 6 + x ^ 4 - x) = 0; rw [h243]; ring
      · refine
          ⟨2 * X ^ 5 + X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 2,
            2 * X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2, ?_⟩;
        change
          (2 * X ^ 5 + X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 2) *
                (X ^ 10 + 2 * X ^ 9 + X ^ 7 + X ^ 6 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 2) +
              (2 * X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2) *
                (2 * X ^ 6 + X ^ 4 - X) =
            1;
        linear_combination
          (2 * X ^ 15 + 3 * X ^ 14 + 3 * X ^ 13 + 4 * X ^ 12 + 4 * X ^ 11 + 2 * X ^ 10 +
                                4 * X ^ 9 +
                              3 * X ^ 8 +
                            2 * X ^ 7 +
                          4 * X ^ 6 +
                        4 * X ^ 5 +
                      3 * X ^ 4 +
                    3 * X ^ 3 +
                  2 * X ^ 2 +
                2 * X +
              1) *
            primeEq

private lemma reduction3 : RP (ZMod 3) = fac3x0 * fac3x1 * fac3x2 := by
  rw [rpFormula]
  have hp : (3 : (ZMod 3)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 3) 3, show (3 : ZMod 3) = 0 by decide, C_0]
  dsimp only [fac3x0, fac3x1, fac3x2];
  linear_combination
    (-X ^ 29 - 15 * X ^ 28 - 2 * X ^ 27 + 199 * X ^ 26 - 4 * X ^ 25 - 947 * X ^ 24 +
                                                      5595 * X ^ 23 -
                                                    4489 * X ^ 22 -
                                                  156878 * X ^ 21 +
                                                59651 * X ^ 20 +
                                              1103644 * X ^ 19 -
                                            101186 * X ^ 18 +
                                          3792756 * X ^ 17 +
                                        33603097 * X ^ 16 -
                                      68975951 * X ^ 15 -
                                    482042765 * X ^ 14 +
                                  124041237 * X ^ 13 +
                                744616882 * X ^ 12 +
                              1110488885 * X ^ 11 +
                            14244727152 * X ^ 10 -
                          917197224 * X ^ 9 -
                        12522186381 * X ^ 8 -
                      53783671747 * X ^ 7 -
                    371104665175 * X ^ 6 +
                  1678821912983 * X ^ 5 +
                731651950515 * X ^ 4 -
              6724690047998 * X ^ 3 +
            28966005425908 * X ^ 2 -
          2989046164389 * X +
        302889802916) *
      hp

private def reps : Id → Equiv.Perm Pt :=
  ![1, Equiv.swap 5 6, Equiv.swap 4 5, Equiv.swap 4 6 * Equiv.swap 4 5,
    Equiv.swap 5 4 * Equiv.swap 4 6, Equiv.swap 4 6, Equiv.swap 2 3,
    Equiv.swap 5 6 * Equiv.swap 2 3, Equiv.swap 4 5 * Equiv.swap 2 3,
    Equiv.swap 4 6 * Equiv.swap 4 5 * Equiv.swap 2 3,
    Equiv.swap 5 4 * Equiv.swap 4 6 * Equiv.swap 2 3, Equiv.swap 4 6 * Equiv.swap 2 3,
    Equiv.swap 3 2 * Equiv.swap 2 4, Equiv.swap 5 6 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 5 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 6 * Equiv.swap 3 5 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 5 3 * Equiv.swap 3 6 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 6 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 4 6 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 3 2 * Equiv.swap 2 5, Equiv.swap 3 6 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 4 6 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 3 4 * Equiv.swap 4 6 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 5 4 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 5 3 * Equiv.swap 3 2 * Equiv.swap 2 6, Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 4 3 * Equiv.swap 4 5 * Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 4 5 * Equiv.swap 3 2 * Equiv.swap 2 6]

private lemma reps_ok (j : Id) : shift (reps j) (pats 0) = pats j :=
  (by decide +kernel : ∀ j : Id, shift (reps j) (pats 0) = pats j) j

private lemma conjugates (j : Id) : ∃ g : Gal(L/ℚ), g (valR 0) = valR j := by
  obtain ⟨g, e⟩ := gall.surjective (reps j); refine ⟨g, ?_⟩;
  rw [val_shift, show gact g = reps j from e, reps_ok]

set_option maxHeartbeats 3000000 in -- Enumerate the action on the thirty planes.
private lemma faithful (g : Equiv.Perm Pt) (H : ∀ j : Id, shift g (pats j) = pats j) :
    g = 1 := by
  have chk :
    ((allPerms 7).filter (fun q ↦ decide (∀ j : Id, shift q (pats j) = pats j))).length = 1 :=
    by decide +kernel
  have one : ∀ j : Id, shift (1 : Equiv.Perm Pt) (pats j) = pats j := by decide +kernel
  have W : g ∈ allPerms 7 :=
    List.mem_toFinset.mp (by rw [allPerms_finset]; exact Finset.mem_univ _)
  have U : (1 : Equiv.Perm Pt) ∈ allPerms 7 :=
    List.mem_toFinset.mp (by rw [allPerms_finset]; exact Finset.mem_univ _)
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp chk
  let l := (allPerms 7).filter (fun q ↦ decide (∀ j : Id, shift q (pats j) = pats j));
  have p : g ∈ l := List.mem_filter.mpr ⟨W, decide_eq_true H⟩;
  have q : (1 : Equiv.Perm Pt) ∈ l := List.mem_filter.mpr ⟨U, decide_eq_true one⟩;
  change l = [a] at ha; rw [ha, List.mem_singleton] at p q; exact p.trans q.symm

private lemma val_normal : IntermediateField.normalClosure ℚ K L = ⊤ := by
  let N := IntermediateField.normalClosure ℚ K L;
  have included (i : Id) : valR i ∈ N := by
    obtain ⟨g, e⟩ := conjugates i;
    apply (g.toAlgHom.comp K.val).fieldRange_le_normalClosure;
    exact ⟨⟨valR 0, IntermediateField.mem_adjoin_simple_self ℚ (valR 0)⟩, e⟩
  change N = ⊤; rw [← IsGalois.fixedField_fixingSubgroup N];
  rw [← IntermediateField.fixedField_bot (F := ℚ) (E := L)];
  apply congrArg IntermediateField.fixedField
  apply (Subgroup.eq_bot_iff_forall _).mpr; intro g hg; apply g_inj; rw [map_one];
  apply faithful; intro i; apply (eq_design _ i i).mp; rw [← val_shift];
  exact (IntermediateField.mem_fixingSubgroup_iff N g).mp hg _ (included i)

private def discRoot {R : Type*} [CommRing R] (v : Pt → R) :=
  ∏ i : Pt, ∏ j ∈ Finset.Ioi i, (v j - v i)

private lemma detDisc {R : Type*} [CommRing R] (v : Pt → R) :
    discRoot v = (Matrix.vandermonde v).det :=
  (Matrix.det_vandermonde v).symm

private lemma discMap {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (v : Pt → R) :
    g (discRoot v) = discRoot (g ∘ v) := by
  simp only [discRoot, map_prod, map_sub, Function.comp_apply]

private lemma discPerm {R : Type*} [CommRing R] (v : Pt → R) (g : Equiv.Perm Pt) :
    discRoot (v ∘ g) = (Equiv.Perm.sign g : ℤˣ).val * discRoot v := by
  rw [detDisc, detDisc];
  exact Matrix.det_permute g (Matrix.vandermonde v)

private noncomputable abbrev δ :=
  discRoot w

private lemma signAct (g : Gal(L/ℚ)) : g δ = ((Equiv.Perm.sign (gact g)) : ℤˣ).val * δ := by
  change g.toRingHom _ = _;
  rw [discMap,
    show g.toRingHom ∘ w = w ∘ gact g from _root_.funext (fun j ↦ (eqAct g j).symm), discPerm]

private lemma sqperm {R : Type*} [CommRing R] (v : Pt → R) (g : Equiv.Perm Pt) :
    discRoot (v ∘ g) ^ 2 = discRoot v ^ 2 := by
  rw [discPerm];
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> rw [h] <;> simp

private lemma discMod (p : ℕ) [Fact p.Prime] (v : Pt → ZMod p) (inj : Function.Injective v)
    (root : ∀ i, hor (v i) = 0) (a : ℤ) (ha : (a : L) = δ ^ 2) :
    (a : ZMod p) = discRoot v ^ 2 := by
  classical
  let number : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance };
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; have pm := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers L) P
  let := mQ; let := lies; let := Ideal.Quotient.field Q;
  let T := NumberField.RingOfIntegers L ⧸ Q; let m := Ideal.Quotient.mk Q;
  let ρ : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have fsplit := congrArg (Polynomial.map m) splitIntegral;
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C] at fsplit
  change ZF T = ∏ j : Pt, (X - C (m (ow j))) at fsplit
  have all (i : Pt) : ∃ j, m (ow j) = ρ (v i) := by
    have h : (ZF T).eval (ρ (v i)) = 0 := by
      rw [← coe_aeval_eq_eval, hEval];
      simpa [hor, map_ofNat] using congrArg ρ (root i)
    rw [fsplit, eval_prod] at h;
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      sub_eq_zero] at h;
    exact h.imp fun j e => e.symm
  choose s hs using all;
  have si : Function.Injective s := fun i j h =>
    inj (ρ.injective ((hs i).symm.trans ((congrArg (fun j => m (ow j)) h).trans (hs j))))
  let σ := Equiv.ofBijective s ((Finite.injective_iff_bijective).mp si);
  have e : (fun i => m (ow (σ i))) = ρ ∘ v := _root_.funext hs
  have aa : (a : 𝓞 L) = discRoot ow ^ 2 := by
    apply Subtype.ext;
    change (a : L) = (algebraMap (𝓞 L) L) (discRoot ow ^ 2); rw [map_pow, discMap]; exact ha
  apply ρ.injective; rw [map_intCast, map_pow, discMap, ← e];
  change _ = discRoot ((m ∘ ow) ∘ σ) ^ 2; rw [sqperm, ← discMap, ← map_pow, ← aa, map_intCast]

private lemma square_disc : δ ^ 2 = -776887 := by
  let ι := algebraMap (𝓞 L) L;
  have int : IsIntegral ℤ (δ ^ 2) := by
    have h : ι (discRoot ow ^ 2) = δ ^ 2 := by rw [map_pow, discMap]; rfl
    exact h ▸ (discRoot ow ^ 2).isIntegral_coe
  obtain ⟨a, ha⟩ :=
    desc _ int
      (fun g ↦ by
        change g.toRingHom _ = _;
        rw [map_pow, discMap,
          show g.toRingHom ∘ w = w ∘ gact g from _root_.funext (fun j ↦ (eqAct g j).symm),
          sqperm])
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift; let v := φ ∘ w
  have bound (i : Pt) : ‖v i‖ ≤ 2 := by
    apply rootBound;
    have h : aeval (w i) f = 0 := (mem_rootSet.mp (label i).property).2; rw [hEval] at h;
    simpa only [v, hor, Function.comp_apply, map_pow, map_one, map_sub, map_zero] using
      congrArg φ h
  have factor (i j : Pt) : ‖v j - v i‖ ≤ 4 :=
    (norm_sub_le ..).trans (by linarith [bound i, bound j])
  have large : ‖discRoot v‖ ≤ 4 ^ 21 := by
    unfold discRoot; rw [norm_prod];
    calc
      _ ≤ ∏ i : Pt, (4 : ℝ) ^ (Finset.Ioi i).card := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _); intro i _; rw [norm_prod];
        exact
          (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ factor i j)).trans
            (by simp)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; congr 1
  have h := congrArg φ ha; change φ.toRingHom _ = φ.toRingHom _ at h;
  rw [map_intCast, map_pow, discMap] at h; change (a : ℂ) = discRoot v ^ 2 at h
  have q : ‖(a : ℂ)‖ ≤ (4 : ℝ) ^ 42 := by
    rw [h, norm_pow];
    exact (pow_le_pow_left₀ (norm_nonneg _) large 2).trans_eq (by ring)
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at q;
  have bd : a.natAbs ≤ 4 ^ 42 := by exact_mod_cast q
  have prime : ∀ i : Fin 10, (primes i).Prime := by
    intro i;
    fin_cases i <;> norm_num [primes, Matrix.cons_val]
  have z :
    ∀ i : Fin 10,
      Function.Injective (vv i) ∧ (∀ j, hor (vv i j) = 0) ∧ discRoot (vv i) ^ 2 = -776887 :=
    by intro i; fin_cases i <;> decide +kernel
  have dvd (i : Fin 10) : (primes i : ℤ) ∣ (a + 776887) := by
    let _ : Fact (primes i).Prime := ⟨prime i⟩; obtain ⟨inj, roots, e⟩ := z i;
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp;
    rw [Int.cast_add, discMod _ _ inj roots a ha, e, Int.cast_ofNat, neg_add_cancel]
  let M := ∏ i : Fin 10, primes i;
  have pair : ∀ i j : Fin 10, i ≠ j → (primes i).Coprime (primes j) := by decide +kernel
  have dz : (∏ i : Fin 10, (primes i : ℤ)) ∣ a + 776887 :=
    Finset.prod_dvd_of_coprime (fun i _ j _ ij ↦ Nat.isCoprime_iff_coprime.mpr (pair i j ij))
      (fun i _ ↦ dvd i)
  rw [← Nat.cast_prod] at dz;
  have dv : M ∣ (a + 776887).natAbs := by
    simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using dz
  have lt : (a + 776887).natAbs < M :=
    (Int.natAbs_add_le a 776887).trans_lt
      ((Nat.add_le_add_right bd _).trans_lt
        (by decide +kernel : 4 ^ 42 + (776887 : ℤ).natAbs < M))
  have zero : a + 776887 = 0 := by
    by_contra ne;
    exact lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dv)
  rw [← ha, show a = -776887 by omega]; norm_num

private noncomputable abbrev quadBase :=
  IntermediateField.adjoin ℚ { δ }

private lemma fixesDisc (g : Gal(L/ℚ)) : g δ = δ ↔ Equiv.Perm.sign (gact g) = 1 := by
  rw [signAct]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (gact g)) with h | h
  · rw [h]; simp only [Units.val_one, Int.cast_one, one_mul]
  · rw [h]; constructor
    · intro eq
      have nz : δ ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff.mpr w_inj) ∘ (detDisc w).symm.trans
      have neg : -δ = δ := by simpa only [Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_one_mul] using eq
      exact (nz (by linear_combination -neg / 2)).elim
    · intro eq; exact ((by decide : (-1 : ℤˣ) ≠ 1) eq).elim

private lemma quadRank : Module.finrank ℚ quadBase = 2 := by
  let q : ℚ[X] := X ^ 2 - C (-776887);
  have irr : Irreducible q :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun r h ↦ by nlinarith [sq_nonneg r]);
  have E : aeval δ q = 0 := by simp [q, square_disc, map_ofNat]
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ _), ←
    minpoly.eq_of_irreducible_of_monic irr E (monic_X_pow_sub_C _ (by decide))];
  exact natDegree_X_pow_sub_C _

private abbrev leftO : Fin 15 → Id :=
  ![0, 3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24, 27, 28]

private abbrev rightO : Fin 15 → Id :=
  ![1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 29]

private def leftReps : Fin 15 → Equiv.Perm Pt :=
  ![1, Equiv.swap 4 6 * Equiv.swap 4 5, Equiv.swap 5 4 * Equiv.swap 4 6,
    Equiv.swap 5 6 * Equiv.swap 2 3, Equiv.swap 4 5 * Equiv.swap 2 3,
    Equiv.swap 4 6 * Equiv.swap 2 3, Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 6 * Equiv.swap 3 5 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 5 3 * Equiv.swap 3 6 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 4 6 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 3 4 * Equiv.swap 4 6 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 5 4 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 4 3 * Equiv.swap 4 5 * Equiv.swap 3 2 * Equiv.swap 2 6]

private lemma leftReps_ok (j : Fin 15) :
    Equiv.Perm.sign (leftReps j) = 1 ∧ shift (leftReps j) (pats 0) = pats (leftO j) :=
  (by decide +kernel :
      ∀ j : Fin 15,
        _root_.And (Equiv.Perm.sign (leftReps j) = 1)
          (shift (leftReps j) (pats 0) = pats (leftO j)))
    j

private def rightReps : Fin 15 → Equiv.Perm Pt :=
  ![Equiv.swap 5 4 * Equiv.swap 4 6, 1, Equiv.swap 4 6 * Equiv.swap 4 5,
    Equiv.swap 4 5 * Equiv.swap 2 3, Equiv.swap 4 6 * Equiv.swap 2 3,
    Equiv.swap 5 6 * Equiv.swap 2 3,
    Equiv.swap 5 3 * Equiv.swap 3 6 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 6 * Equiv.swap 3 5 * Equiv.swap 3 2 * Equiv.swap 2 4,
    Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 3 4 * Equiv.swap 4 6 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 4 6 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 5,
    Equiv.swap 4 3 * Equiv.swap 4 5 * Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 5 4 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 6,
    Equiv.swap 3 2 * Equiv.swap 2 6]

private lemma rightReps_ok (j : Fin 15) :
    Equiv.Perm.sign (rightReps j) = 1 ∧ shift (rightReps j) (pats 2) = pats (rightO j) :=
  (by decide +kernel :
      ∀ j : Fin 15,
        _root_.And (Equiv.Perm.sign (rightReps j) = 1)
          (shift (rightReps j) (pats 2) = pats (rightO j)))
    j

private def orientation (t : Design) : ℤˣ :=
  if t ∈ (Finset.univ.image (pats ∘ leftO)) then 1 else -1

private lemma parity (g : Equiv.Perm Pt) (j : Id) :
    orientation (shift g (pats j)) = Equiv.Perm.sign g * orientation (pats j) := by
  have swaps :
    ∀ u v : Pt,
      u ≠ v →
        ∀ j : Id, orientation (shift (Equiv.swap u v) (pats j)) = -orientation (pats j) :=
    by decide +kernel
  induction g using Equiv.Perm.swap_induction_on generalizing j with
  | one =>
    change orientation ((Equiv.refl Pt).finsetCongr.finsetCongr (pats j)) = _
    simp only [Equiv.finsetCongr_refl, Equiv.refl_apply, map_one, one_mul]
  | swap_mul h a b ab ih =>
    obtain ⟨q, H⟩ := permutes h
    rw [shifts, H, swaps a b ab, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ab, neg_one_mul,
      neg_mul, ← ih j, H]

set_option maxHeartbeats 3000000 in -- Check the two parity orbits of Fano planes.
private lemma quadFactors :
    ∃ a b : (↥quadBase)[X],
      a.Monic ∧
        b.Monic ∧
          Irreducible a ∧
            Irreducible b ∧
              a ≠ b ∧ a.natDegree = 15 ∧ b.natDegree = 15 ∧ RP (↥quadBase) = a * b := by
  classical
  let F := quadBase; let a := minpoly (↥F) (valR 0); let b := minpoly (↥F) (valR 2);
  let G := RP (↥F); have galois : IsGalois (↥F) L := IsGalois.tower_top_of_isGalois ℚ (↥F) L
  have div (i : Id) : minpoly (↥F) (valR i) ∣ G := by
    apply minpoly.dvd; rw [aeval_def, eval₂_eq_eval_map];
    have E : G.map (algebraMap (↥F) L) = RP L := by dsimp only [G]; rw [RP, map_map]; congr 1
    rw [E, ← crt_exact, VP, eval_prod]; apply Finset.prod_eq_zero (Finset.mem_univ i);
    simp [valR]
  have even (g : Equiv.Perm Pt) (sg : Equiv.Perm.sign g = 1) :
    ∃ s : Gal(L/↥F), s.toRingHom = (gall.symm g).toRingHom := by
    let h := gall.symm g;
    have H : h ∈ F.fixingSubgroup :=
      (fixing δ h).mpr
        ((fixesDisc h).mpr
          (by
            change Equiv.Perm.sign (gall (gall.symm g)) = 1;
            rw [gall.apply_symm_apply, sg]));
    exact ⟨F.fixingSubgroupEquiv ⟨h, H⟩, rfl⟩
  have lower (i : Id) (o : Fin 15 → Id) (oi : Function.Injective o)
    (rep : Fin 15 → Equiv.Perm Pt)
    (H : ∀ j, Equiv.Perm.sign (rep j) = 1 ∧ shift (rep j) (pats i) = pats (o j)) :
    15 ≤ (minpoly (↥F) (valR i)).natDegree := by
    let P := minpoly (↥F) (valR i); let S := Finset.univ.image (valR ∘ o);
    have card : S.card = 15 := by
      rw [Finset.card_image_of_injective _ (allDistinct.comp oi)];
      rfl
    have W :=
      Polynomial.card_le_degree_of_subset_roots (p := P.map (algebraMap (↥F) L)) (Z := S)
        (by
          intro x hx; change x ∈ S at hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx;
          obtain ⟨s, hs⟩ := even _ (H j).1;
          have e : s (valR i) = valR (o j) := by
            change s.toRingHom _ = _; rw [hs];
            change (gall.symm (rep j)) (valR i) = _;
            rw [val_shift, show gact (gall.symm (rep j)) = rep j from gall.apply_symm_apply _,
              (H j).2]
          rw [mem_roots ((minpoly.monic (IsIntegral.of_finite (↥F) _)).map _).ne_zero,
            IsRoot.def, eval_map, ← aeval_def];
          change aeval (valR (o j)) P = 0; rw [← e];
          exact minpoly.aeval_algHom _ s.toAlgHom _)
    rw [card, (minpoly.monic (IsIntegral.of_finite (↥F) _)).natDegree_map] at W; exact W
  have ma : a.Monic := minpoly.monic (IsIntegral.of_finite (↥F) _);
  have mb : b.Monic := minpoly.monic (IsIntegral.of_finite (↥F) _);
  have ia : Irreducible a := minpoly.irreducible (IsIntegral.of_finite (↥F) _);
  have ib : Irreducible b := minpoly.irreducible (IsIntegral.of_finite (↥F) _)
  have ne : a ≠ b := by
    intro eq;
    obtain ⟨g, h⟩ :=
      minpoly.exists_algEquiv_of_root' (K := ↥F) (x := valR 2) (y := valR 0)
        (IsIntegral.of_finite (↥F) _).isAlgebraic
        (by change aeval _ a = 0; rw [eq]; exact minpoly.aeval _ _)
    let h' := g.restrictScalars ℚ;
    have fix : h' δ = δ := g.commutes ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ _⟩;
    have sg : Equiv.Perm.sign (gact h') = 1 := (fixesDisc h').mp fix;
    have mov : shift (gact h') (pats 0) = pats 2 :=
      (eq_design ..).mp ((val_shift h' 0).symm.trans h)
    have E := parity (gact h') 0; rw [mov, sg, one_mul] at E;
    exact (by decide +kernel : orientation (pats 2) ≠ orientation (pats 0)) E
  have la := lower 0 leftO (by decide +kernel) leftReps leftReps_ok;
  have lb := lower 2 rightO (by decide +kernel) rightReps rightReps_ok
  have co : IsCoprime a b :=
    ia.coprime_iff_not_dvd.mpr
      (fun d ↦
        ne
          (eq_of_monic_of_dvd_of_natDegree_le ma mb d
              (natDegree_eq_of_degree_eq
                  (degree_eq_degree_of_associated (ia.associated_of_dvd ib d))).ge).symm)
  have D : a * b ∣ G := co.mul_dvd (div 0) (div 2);
  have H := natDegree_le_of_dvd D (RPmon (↥F)).ne_zero; rw [ma.natDegree_mul mb, RPdeg] at H;
  change 15 ≤ a.natDegree at la; change 15 ≤ b.natDegree at lb;
  exact
    ⟨a, b, ma, mb, ia, ib, ne, by omega, by omega,
      eq_of_monic_of_dvd_of_natDegree_le (ma.mul mb) (RPmon _) D
        (by rw [ma.natDegree_mul mb, RPdeg]; omega)⟩

private noncomputable abbrev Fs2 : Fin 6 → (ZMod 2)[X] :=
  ![fac2x0, fac2x1, fac2x2, fac2x3, fac2x4, fac2x5]

private lemma reduced2 :
    Function.Injective Fs2 ∧
      (∀ i : Fin 6,
          (Fs2 i).Monic ∧
            Irreducible (Fs2 i) ∧ (Fs2 i).natDegree = (![1, 1, 7, 7, 7, 7] : Fin 6 → ℕ) i) ∧
        RP (ZMod 2) = ∏ i : Fin 6, Fs2 i ∧ (RP (ZMod 2)).Separable := by
  have inj : Function.Injective Fs2 := by
    intro i j H
    let key (x : (ZMod 2)[X]) : Fin 8 → ZMod 2 := fun k ↦ x.coeff k.val
    let cols : Fin 6 → Fin 8 → ZMod 2 :=
      ![![0, 1, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1, 1, 1],
        ![1, 0, 0, 1, 1, 1, 0, 1], ![1, 0, 1, 1, 1, 0, 0, 1], ![1, 1, 0, 1, 0, 1, 0, 1]]
    have h : ∀ i, key (Fs2 i) = cols i := by
      intro i; funext j;
      fin_cases i <;> fin_cases j <;>
        norm_num [key, cols, Fs2, fac2x0, fac2x1, fac2x2, fac2x3, fac2x4, fac2x5, coeff_X_pow,
          coeff_one, coeff_X, coeff_ofNat_mul, coeff_C, ← C_ofNat]
    apply (show Function.Injective cols by decide +kernel); rw [← h, ← h, H]
  have cert (i : Fin 6) :
    (Fs2 i).Monic ∧
      Irreducible (Fs2 i) ∧ (Fs2 i).natDegree = (![1, 1, 7, 7, 7, 7] : Fin 6 → ℕ) i := by
    fin_cases i
    · exact
        ⟨by change fac2x0.Monic; dsimp [fac2x0]; monicity!, irrfac2x0, by
          change fac2x0.natDegree = 1; dsimp [fac2x0]; compute_degree!⟩
    · exact
        ⟨by change fac2x1.Monic; dsimp [fac2x1]; monicity!, irrfac2x1, by
          change fac2x1.natDegree = 1; dsimp [fac2x1]; compute_degree!⟩
    · exact
        ⟨by change fac2x2.Monic; dsimp [fac2x2]; monicity!, irrfac2x2, by
          change fac2x2.natDegree = 7; dsimp [fac2x2]; compute_degree!⟩
    · exact
        ⟨by change fac2x3.Monic; dsimp [fac2x3]; monicity!, irrfac2x3, by
          change fac2x3.natDegree = 7; dsimp [fac2x3]; compute_degree!⟩
    · exact
        ⟨by change fac2x4.Monic; dsimp [fac2x4]; monicity!, irrfac2x4, by
          change fac2x4.natDegree = 7; dsimp [fac2x4]; compute_degree!⟩
    · exact
        ⟨by change fac2x5.Monic; dsimp [fac2x5]; monicity!, irrfac2x5, by
          change fac2x5.natDegree = 7; dsimp [fac2x5]; compute_degree!⟩
  have eq : RP (ZMod 2) = ∏ i : Fin 6, Fs2 i := by
    rw [reduction2];
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one];
    change _ = fac2x0 * (fac2x1 * (fac2x2 * (fac2x3 * (fac2x4 * (fac2x5))))); ring
  refine ⟨inj, cert, eq, ?_⟩; rw [eq];
  apply
    Polynomial.separable_prod _ (fun i ↦ PerfectField.separable_of_irreducible (cert i).2.1);
  intro i j ne
  apply (cert i).2.1.coprime_iff_not_dvd.mpr; intro D;
  have e : Associated (Fs2 i) (Fs2 j) := (cert i).2.1.associated_of_dvd (cert j).2.1 D;
  exact
    ne
      (inj
        (eq_of_monic_of_dvd_of_natDegree_le (cert i).1 (cert j).1 D
            (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated e)).ge).symm)

private noncomputable abbrev Fs3 : Fin 3 → (ZMod 3)[X] :=
  ![fac3x0, fac3x1, fac3x2]

private lemma reduced3 :
    Function.Injective Fs3 ∧
      (∀ i : Fin 3,
          (Fs3 i).Monic ∧
            Irreducible (Fs3 i) ∧ (Fs3 i).natDegree = (![10, 10, 10] : Fin 3 → ℕ) i) ∧
        RP (ZMod 3) = ∏ i : Fin 3, Fs3 i ∧ (RP (ZMod 3)).Separable := by
  have inj : Function.Injective Fs3 := by
    intro i j H
    let key (x : (ZMod 3)[X]) : Fin 11 → ZMod 3 := fun k ↦ x.coeff k.val
    let cols : Fin 3 → Fin 11 → ZMod 3 :=
      ![![1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1], ![2, 2, 0, 1, 2, 1, 1, 0, 0, 1, 1],
        ![2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 1]]
    have h : ∀ i, key (Fs3 i) = cols i := by
      intro i; funext j;
      fin_cases i <;> fin_cases j <;>
        norm_num [key, cols, Fs3, fac3x0, fac3x1, fac3x2, coeff_X_pow, coeff_one, coeff_X,
          coeff_ofNat_mul, coeff_C, ← C_ofNat]
    apply (show Function.Injective cols by decide +kernel); rw [← h, ← h, H]
  have cert (i : Fin 3) :
    (Fs3 i).Monic ∧ Irreducible (Fs3 i) ∧ (Fs3 i).natDegree = (![10, 10, 10] : Fin 3 → ℕ) i := by
    fin_cases i
    · exact
        ⟨by change fac3x0.Monic; dsimp [fac3x0]; monicity!, irrfac3x0, by
          change fac3x0.natDegree = 10; dsimp [fac3x0]; compute_degree!⟩
    · exact
        ⟨by change fac3x1.Monic; dsimp [fac3x1]; monicity!, irrfac3x1, by
          change fac3x1.natDegree = 10; dsimp [fac3x1]; compute_degree!⟩
    · exact
        ⟨by change fac3x2.Monic; dsimp [fac3x2]; monicity!, irrfac3x2, by
          change fac3x2.natDegree = 10; dsimp [fac3x2]; compute_degree!⟩
  have eq : RP (ZMod 3) = ∏ i : Fin 3, Fs3 i := by
    rw [reduction3];
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one];
    change _ = fac3x0 * (fac3x1 * (fac3x2)); ring
  refine ⟨inj, cert, eq, ?_⟩; rw [eq];
  apply
    Polynomial.separable_prod _ (fun i ↦ PerfectField.separable_of_irreducible (cert i).2.1);
  intro i j ne
  apply (cert i).2.1.coprime_iff_not_dvd.mpr; intro D;
  have e : Associated (Fs3 i) (Fs3 j) := (cert i).2.1.associated_of_dvd (cert j).2.1 D;
  exact
    ne
      (inj
        (eq_of_monic_of_dvd_of_natDegree_le (cert i).1 (cert j).1 D
            (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated e)).ge).symm)

end SepticPlaneField
open SepticPlaneField Polynomial IntermediateField

/-- **The degree-thirty field of a Fano plane on the roots of a septic.**

On the seven roots of $X^7-X-1$, take the three-point lines of a Fano plane. The sum of
the seven products of roots on these lines has thirty distinct conjugates. It generates
the fixed field of the plane automorphism group of order $168$. Its normal closure is
the original splitting field, with group $S_7$. Over the quadratic field generated by
the square root of the discriminant $-776887$, the degree-thirty polynomial splits into
two distinct irreducible factors of degree fifteen.

Source: Keith Conrad, [*Recognizing Galois Groups $S_n$ and $A_n$*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf#page=3),
Example 2.4, p. 3, supplies the septic and its symmetric group. The plane sums, their
minimal polynomial, the fixed field and the quadratic factorization are derived here. -/
public theorem degree_thirty_fano_plane_field_symmetric_septic :
    let res : ℚ[X] :=
      X ^ 30 - 42 * X ^ 28 + 609 * X ^ 26 - 2828 * X ^ 24 + 16807 * X ^ 23 - 13440 * X ^ 22 -
                                                  470596 * X ^ 21 +
                                                179004 * X ^ 20 +
                                              3310979 * X ^ 19 -
                                            303506 * X ^ 18 +
                                          11378339 * X ^ 17 +
                                        100809363 * X ^ 16 -
                                      206927784 * X ^ 15 -
                                    1446128222 * X ^ 14 +
                                  372123787 * X ^ 13 +
                                2233850724 * X ^ 12 +
                              3331466733 * X ^ 11 +
                            42734181525 * X ^ 10 -
                          2751591619 * X ^ 9 -
                        37566559093 * X ^ 8 -
                      161351015189 * X ^ 7 -
                    1113313995493 * X ^ 6 +
                  5036465738969 * X ^ 5 +
                2194955851571 * X ^ 4 -
              20174070143976 * X ^ 3 +
            86898016277732 * X ^ 2 -
          8967138493159 * X +
        908669408752
    let f : ℚ[X] := X ^ 7 - X - 1;
    let L := f.SplittingField;
    let Pt := Fin 7
    let plane : Finset (Finset Pt) :=
      {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, { 1, 3, 5 }, { 1, 4, 6 }, { 2, 3, 6 }, { 2, 4, 5 }}
    ∃ e : Pt ≃ f.rootSet L,
      ∃ d : Fin 30 → Finset (Finset Pt),
        let z (j : Pt) : L := (e j).val;
        let v (j : Fin 30) := ∑ l ∈ d j, ∏ i ∈ l, z i
        let K := IntermediateField.adjoin ℚ {v 0};
        let δ := ∏ i : Pt, ∏ j ∈ Finset.Ioi i, (z j - z i);
        let F := IntermediateField.adjoin ℚ { δ }
        Set.range d = Set.range (fun g : Equiv.Perm Pt ↦ g.finsetCongr.finsetCongr plane) ∧
          Function.Injective v ∧
            (∀ π : Equiv.Perm Pt, ∃ g : L ≃ₐ[ℚ] L, ∀ j, g (z j) = z (π j)) ∧
              minpoly ℚ (v 0) = res ∧
                Module.finrank ℚ K = 30 ∧
                  Nat.card K.fixingSubgroup = 168 ∧
                    (∀ (g : L ≃ₐ[ℚ] L) (π : Equiv.Perm Pt),
                        (∀ j, g (z j) = z (π j)) →
                          (g ∈ K.fixingSubgroup ↔ π.finsetCongr.finsetCongr (d 0) = d 0)) ∧
                      K = IntermediateField.fixedField K.fixingSubgroup ∧
                        IntermediateField.normalClosure ℚ K L = ⊤ ∧
                          Module.finrank ℚ L = 5040 ∧
                            δ ^ 2 = -776887 ∧
                              Module.finrank ℚ F = 2 ∧
                                ∃ a b : (↥F)[X],
                                  a.Monic ∧
                                    b.Monic ∧
                                      Irreducible a ∧
                                        Irreducible b ∧
                                          a ≠ b ∧
                                            a.natDegree = 15 ∧
                                              b.natDegree = 15 ∧
                                                (minpoly ℚ (v 0)).map (algebraMap ℚ F) =
                                                  a * b := by
  intro res f' L' Pt' plane; refine ⟨label, pats, ?_⟩; intro z v K' δ' F
  refine
    ⟨?_, allDistinct, ?_, minVal.trans (rpFormula ℚ), degreeK, ?_, ?_,
      (IsGalois.fixedField_fixingSubgroup K).symm, val_normal, degreeL, square_disc, quadRank,
      ?_⟩
  · ext x; constructor
    · rintro ⟨j, rfl⟩; exact ⟨reps j, reps_ok j⟩
    · rintro ⟨g, rfl⟩; obtain ⟨q, h⟩ := permutes g; exact ⟨q 0, (h 0).symm⟩
  · intro π; obtain ⟨g, e⟩ := gall.surjective π;
    exact
      ⟨g, fun i ↦
        (eqAct g i).symm.trans (congrArg w (congrArg (fun q : Equiv.Perm Pt ↦ q i) e))⟩
  · change Nat.card K.fixingSubgroup = 168; rw [st_eq, same_card, st_count]
  · intro g π h; have eq : gact g = π := Equiv.ext (fun i ↦ w_inj ((eqAct g i).trans (h i)));
    rw [show K' = K from rfl, st_eq, ← eq]; rfl
  · obtain ⟨a, b, M, N, I, J, ne, da, db, P⟩ := quadFactors;
    refine ⟨a, b, M, N, I, J, ne, da, db, ?_⟩; change (minpoly ℚ (valR 0)).map _ = _;
    rw [minVal]; change (RP ℚ).map (algebraMap ℚ (↥quadBase)) = a * b; apply Eq.trans _ P;
    rw [RP, Polynomial.map_map]; congr 1

/-- **Prime reductions of the Fano-plane polynomial.**

At two the Fano-plane polynomial has two linear factors and four irreducible factors of
degree seven. At three it has three irreducible factors of degree ten. Both reductions
are separable.

Source: Keith Conrad, [*Recognizing Galois Groups $S_n$ and $A_n$*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf#page=3),
Example 2.4, p. 3. The prime reductions of the resolvent are derived here. -/
public theorem prime_reductions_fano_plane_polynomial :
    let f : ℤ[X] :=
      X ^ 30 - 42 * X ^ 28 + 609 * X ^ 26 - 2828 * X ^ 24 + 16807 * X ^ 23 - 13440 * X ^ 22 -
                                                  470596 * X ^ 21 +
                                                179004 * X ^ 20 +
                                              3310979 * X ^ 19 -
                                            303506 * X ^ 18 +
                                          11378339 * X ^ 17 +
                                        100809363 * X ^ 16 -
                                      206927784 * X ^ 15 -
                                    1446128222 * X ^ 14 +
                                  372123787 * X ^ 13 +
                                2233850724 * X ^ 12 +
                              3331466733 * X ^ 11 +
                            42734181525 * X ^ 10 -
                          2751591619 * X ^ 9 -
                        37566559093 * X ^ 8 -
                      161351015189 * X ^ 7 -
                    1113313995493 * X ^ 6 +
                  5036465738969 * X ^ 5 +
                2194955851571 * X ^ 4 -
              20174070143976 * X ^ 3 +
            86898016277732 * X ^ 2 -
          8967138493159 * X +
        908669408752
    (let P := f.map (Int.castRingHom (ZMod 2));
      P.Separable ∧
        ∃ q : Fin 6 → (ZMod 2)[X],
          Function.Injective q ∧
            (∀ j,
                (q j).Monic ∧
                  Irreducible (q j) ∧ (q j).natDegree = (![1, 1, 7, 7, 7, 7] : Fin 6 → ℕ) j) ∧
              P = ∏ j, q j) ∧
      (let P := f.map (Int.castRingHom (ZMod 3));
      P.Separable ∧
        ∃ q : Fin 3 → (ZMod 3)[X],
          Function.Injective q ∧
            (∀ j,
                (q j).Monic ∧
                  Irreducible (q j) ∧ (q j).natDegree = (![10, 10, 10] : Fin 3 → ℕ) j) ∧
              P = ∏ j, q j) := by
  intro f; constructor
  · intro P; have eq : P = RP (ZMod 2) := by rw [rpFormula]; simp [P, f, Polynomial.map_ofNat]
    rw [eq]; obtain ⟨I, H, E, S⟩ := reduced2; exact ⟨S, Fs2, I, H, E⟩
  · intro P; have eq : P = RP (ZMod 3) := by rw [rpFormula]; simp [P, f, Polynomial.map_ofNat]
    rw [eq]; obtain ⟨I, H, E, S⟩ := reduced3; exact ⟨S, Fs3, I, H, E⟩

end MetaMathlibExt
