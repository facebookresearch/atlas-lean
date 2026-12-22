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
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Two sextic fields with the same symmetric normal closure -/

namespace MetaMathlibExt
namespace SexticTwinField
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
  Fin 6

private abbrev Id :=
  Fin 6

private abbrev Edge :=
  Finset Pt

private abbrev Design :=
  Finset (Finset Edge)

private def pats : Id → Design :=
  ![{{{0, 1}, { 2, 3 }, { 4, 5 }}, {{0, 2}, { 1, 4 }, { 3, 5 }}, {{0, 3}, { 1, 5 }, { 2, 4 }},
      {{0, 4}, { 1, 3 }, { 2, 5 }}, {{0, 5}, { 1, 2 }, { 3, 4 }}},
    {{{0, 1}, { 2, 3 }, { 4, 5 }}, {{0, 2}, { 1, 5 }, { 3, 4 }}, {{0, 3}, { 1, 4 }, { 2, 5 }},
      {{0, 4}, { 1, 2 }, { 3, 5 }}, {{0, 5}, { 1, 3 }, { 2, 4 }}},
    {{{0, 1}, { 2, 4 }, { 3, 5 }}, {{0, 2}, { 1, 3 }, { 4, 5 }}, {{0, 3}, { 1, 4 }, { 2, 5 }},
      {{0, 4}, { 1, 5 }, { 2, 3 }}, {{0, 5}, { 1, 2 }, { 3, 4 }}},
    {{{0, 1}, { 2, 4 }, { 3, 5 }}, {{0, 2}, { 1, 5 }, { 3, 4 }}, {{0, 3}, { 1, 2 }, { 4, 5 }},
      {{0, 4}, { 1, 3 }, { 2, 5 }}, {{0, 5}, { 1, 4 }, { 2, 3 }}},
    {{{0, 1}, { 2, 5 }, { 3, 4 }}, {{0, 2}, { 1, 3 }, { 4, 5 }}, {{0, 3}, { 1, 5 }, { 2, 4 }},
      {{0, 4}, { 1, 2 }, { 3, 5 }}, {{0, 5}, { 1, 4 }, { 2, 3 }}},
    {{{0, 1}, { 2, 5 }, { 3, 4 }}, {{0, 2}, { 1, 4 }, { 3, 5 }}, {{0, 3}, { 1, 2 }, { 4, 5 }},
      {{0, 4}, { 1, 5 }, { 2, 3 }}, {{0, 5}, { 1, 3 }, { 2, 4 }}}]

private noncomputable abbrev ZF (R : Type*) [CommRing R] : R[X] :=
  X ^ 6 + X ^ 4 + X + 3

private noncomputable abbrev f :=
  ZF ℚ

private noncomputable abbrev L : Type :=
  f.SplittingField

private noncomputable abbrev Roots :=
  f.rootSet L

private def shift (g : Equiv.Perm Pt) : Equiv.Perm Design :=
  g.finsetCongr.finsetCongr.finsetCongr

private def value {R : Type*} [CommRing R] (w : Pt → R) (Q : Design) :=
  ∑ s ∈ Q, (∑ e ∈ s, ∏ i ∈ e, w i) ^ 3

private lemma mapValue {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (w : Pt → R)
    (Q : Design) : g (value w Q) = value (g ∘ w) Q := by simp [value, map_sum, map_prod]

private lemma changeValue {R : Type*} [CommRing R] (g : Equiv.Perm Pt) (w : Pt → R)
    (Q : Design) : value (w ∘ g) Q = value w (shift g Q) := by
  simp [value, shift, Equiv.finsetCongr_apply, Finset.sum_map, Finset.prod_map]

private def pointSet : Finset Design :=
  Finset.univ.image pats

private lemma shifts (g h : Equiv.Perm Pt) (Q : Design) :
    shift (g * h) Q = shift g (shift h Q) := by
  change ((h.trans g).finsetCongr.finsetCongr.finsetCongr) Q = _;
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
          change ((Equiv.refl Pt).finsetCongr.finsetCongr.finsetCongr) _ = _;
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

private lemma zDegree (R : Type*) [CommRing R] [Nontrivial R] : (ZF R).natDegree = 6 := by
  dsimp [ZF]; compute_degree!

private lemma zMap {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) :
    (ZF R).map g = ZF T := by simp [ZF]

private abbrev hor {R : Type*} [CommRing R] (x : R) :=
  x ^ 6 + x ^ 4 + x + 3

private lemma hEval {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (x : T) :
    aeval x (ZF R) = hor x := by simp [ZF, hor, map_ofNat]

private lemma sepFld (R : Type*) [Field R] (D : (13353595 : R) ≠ 0) : (ZF R).Separable := by
  have H :
    (-378396 * X ^ 4 - 247392 * X ^ 3 + 333012 * X ^ 2 - 1215336 * X + 4414228) * ZF R +
        (63066 * X ^ 5 + 41232 * X ^ 4 - 34480 * X ^ 3 + 216300 * X ^ 2 - 768220 * X +
            110911) *
          (ZF R).derivative =
      (13353595 : R[X]) :=
    by simp [ZF, derivative_add, map_ofNat]; ring
  refine
    ⟨C (13353595 : R)⁻¹ *
        (-378396 * X ^ 4 - 247392 * X ^ 3 + 333012 * X ^ 2 - 1215336 * X + 4414228),
      C (13353595 : R)⁻¹ *
        (63066 * X ^ 5 + 41232 * X ^ 4 - 34480 * X ^ 3 + 216300 * X ^ 2 - 768220 * X +
          110911),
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
  simp only [zMap, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C];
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
  simp only [zMap, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at fsplit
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

private lemma rootBound (x : ℂ) (h : hor x = 0) : ‖x‖ ≤ 4 := by
  by_contra! H
  have eq : x ^ 6 = -(x ^ 4 + x + 3) := by dsimp [hor] at h; linear_combination h
  have b := norm_add_le (x ^ 4 + x) (3 : ℂ); have c := norm_add_le (x ^ 4) x
  have t := congrArg norm eq; rw [norm_pow, norm_neg] at t; rw [norm_pow] at c; norm_num at b
  have h1 : 4 ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ H (by norm_num) (by decide)
  have h2 : 4 ^ 3 < ‖x‖ ^ 3 := pow_lt_pow_left₀ H (by norm_num) (by decide)
  nlinarith [mul_nonneg (show 0 ≤ ‖x‖ ^ 2 - 2 by linarith) (pow_nonneg (norm_nonneg x) 4),
    mul_nonneg (show 0 ≤ ‖x‖ ^ 3 - 2 by linarith) (norm_nonneg x)]

private abbrev B : ℕ :=
  552960

private lemma bounds (k : ℕ) (a : ℤ) (ha : (a : L) = (VP w).coeff k) :
    a.natAbs ≤ (1 + B) ^ 6 := by
  let g : L →ₐ[ℚ] ℂ := IsAlgClosed.lift; let v := g ∘ w;
  have roots (i : Pt) : ‖v i‖ ≤ 4 := by
    apply rootBound;
    have H : aeval (w i) f = 0 := (mem_rootSet.mp (label i).property).2; rw [hEval] at H;
    simpa only [v, Function.comp_apply, hor, map_sub, map_add, map_pow, map_ofNat, map_zero,
      map_one] using congrArg g H
  have shape : ∀ i : Id, (pats i).card = 5 ∧ ∀ s ∈ pats i, s.card = 3 ∧ ∀ e ∈ s, e.card = 2 := by
    intro i;
    have z :
      ∀ i : Id,
        (pats i).card = 5 ∧
          ((pats i).filter (fun s ↦ s.card ≠ 3 ∨ (s.filter (fun e ↦ e.card ≠ 2)).card ≠ 0)) =
            ∅ :=
      by decide +kernel
    obtain ⟨a, c⟩ := z i; refine ⟨a, fun s hs ↦ ?_⟩;
    have h :
      s ∉ (pats i).filter (fun s ↦ s.card ≠ 3 ∨ (s.filter (fun e ↦ e.card ≠ 2)).card ≠ 0) :=
      by rw [c]; simp
    simp only [Finset.mem_filter, hs, true_and, not_or, not_not, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at h;
    simpa only [not_not] using h
  have vb (j : Id) : ‖value v (pats j)‖ ≤ B := by
    have b := shape j;
    apply (norm_sum_le ..).trans;
    calc
      _ ≤ ∑ _ ∈ pats j, ((3 * 4 ^ 2 : ℝ) ^ 3) := by
        apply Finset.sum_le_sum; intro s hs;
        rw [norm_pow]; apply pow_le_pow_left₀ (norm_nonneg _); apply (norm_sum_le ..).trans;
        calc
          _ ≤ ∑ _ ∈ s, (4 : ℝ) ^ 2 := by
            apply Finset.sum_le_sum; intro e he; rw [norm_prod];
            simpa [(b.2 s hs).2 e he] using
              Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (v i)) (fun i _ ↦ roots i) (s := e)
          _ = _ := by simp [(b.2 s hs).1]
      _ = _ := by norm_num [b.1, B]
  have z := congrArg g ha; change g.toRingHom _ = g.toRingHom _ at z;
  rw [map_intCast, ← coeff_map, vpMap] at z
  let V := List.ofFn (fun j : Id ↦ value v (pats j));
  have H :=
    boundCoeffs V B (by intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact vb j) k
  have E : (V.map (fun x ↦ X - C x)).prod = VP v := by
    dsimp only [V];
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  change (a : ℂ) = (VP v).coeff k at z
  rw [E, show V.length = 6 by simp [V], ← z, Complex.norm_intCast, ← Int.cast_abs, ←
    Int.natCast_natAbs, Int.cast_natCast] at H;
  exact_mod_cast H

private abbrev target : List ℤ :=
  [-557365951061, -25197287451, 1669759125, -29050922, 219399, -762, 1]

private noncomputable abbrev RP (R : Type*) [CommRing R] : R[X] :=
  (enc target).map (Int.castRingHom R)

private abbrev primes : Fin 9 → ℕ :=
  ![2053, 5437, 8783, 19717, 21341, 46867, 51539, 53783, 72547]

private abbrev witness : Fin 9 → Pt → ℕ :=
  ![![336, 1029, 1044, 1820, 1956, 2027], ![594, 862, 1372, 1414, 2253, 4379],
    ![967, 1951, 4276, 4442, 6430, 8283], ![3632, 12986, 14255, 14387, 15623, 17985],
    ![6351, 12492, 15573, 16287, 16840, 17821], ![5955, 8845, 22361, 27985, 31077, 44378],
    ![818, 9141, 26946, 33967, 37848, 45897], ![1313, 7958, 8637, 17001, 28529, 44128],
    ![6532, 21412, 34412, 46053, 52713, 56519]]

private def vv (i : Fin 9) (j : Pt) : ZMod (primes i) :=
  witness i j

private lemma crt_exact : VP w = RP L := by
  have prime : ∀ i : Fin 9, (primes i).Prime := by
    intro i;
    fin_cases i <;> norm_num [primes, Matrix.cons_val]
  have checks :
    ∀ i : Fin 9,
      Function.Injective (vv i) ∧
        (∀ j, hor (vv i j) = 0) ∧
          arr (vv i) = target.map (fun x : ℤ ↦ (x : ZMod (primes i))) :=
    by intro i; fin_cases i <;> decide +kernel
  ext k; obtain ⟨a, ha⟩ := isInt k; let b := target.getD k 0;
  have hb : b.natAbs ≤ (1 + B) ^ 6 := by
    by_cases hk : k < 7
    · exact
        (by decide +kernel : ∀ i : Fin 7, (target.getD i.val 0).natAbs ≤ (1 + B) ^ 6) ⟨k, hk⟩
    · have z : b = 0 := by
        change target.getD k 0 = 0;
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by change 7 ≤ k; omega)]; rfl
      simp [z]
  have cm (i : Fin 9) : (primes i : ℤ) ∣ (a - b) := by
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
  let M := ∏ i : Fin 9, primes i;
  have pair : ∀ i j : Fin 9, i ≠ j → (primes i).Coprime (primes j) := by decide +kernel
  have dz : (∏ i : Fin 9, (primes i : ℤ)) ∣ (a - b) :=
    Finset.prod_dvd_of_coprime (fun i _ j _ ij ↦ Nat.isCoprime_iff_coprime.mpr (pair i j ij))
      (fun i _ ↦ cm i)
  have dv : M ∣ (a - b).natAbs := by
    rw [← Nat.cast_prod] at dz;
    simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using dz
  have sm : (a - b).natAbs < M :=
    (Int.natAbs_sub_le a b).trans_lt
      ((Nat.add_le_add (bounds k a ha) hb).trans_lt
        (by decide +kernel : (1 + B) ^ 6 + (1 + B) ^ 6 < M))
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

private instance primeLongCycle : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private instance primeOrderCycle : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private instance primeSwap : Fact (Nat.Prime 311) :=
  ⟨by decide +kernel⟩

private lemma longCycle : ∃ h ∈ gact.range, orderOf h = 5 ∧ h.support.card = 5 := by
  have pow (T : Type) [Field T] [CharP T 11] (x : T) (hx : hor x = 0) : x ^ (11 ^ 5) = x := by
    have hp : (11 : T) = 0 := CharP.cast_eq_zero T 11
    have h2 : x ^ 2 = x ^ 2 :=
      calc
        _ = (x) ^ 2 := by ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (0) * hx + (0) * hp
    have h4 : x ^ 4 = x ^ 4 :=
      calc
        _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (0) * hx + (0) * hp
    have h9 : x ^ 9 = x ^ 5 + 10 * x ^ 4 + 8 * x ^ 3 + x ^ 2 + 3 * x :=
      calc
        _ = (x ^ 4) ^ 2 * x := by rw [← h4]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination (x ^ 3 - x) * hx + (-x ^ 4 - x ^ 3) * hp
    have h19 : x ^ 19 = 7 * x ^ 5 + 8 * x ^ 4 + 6 * x ^ 3 + 6 * x ^ 2 + 10 * x + 3 :=
      calc
        _ = (x ^ 5 + 10 * x ^ 4 + 8 * x ^ 3 + x ^ 2 + 3 * x) ^ 2 * x := by rw [← h9]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (x ^ 5 + 20 * x ^ 4 + 115 * x ^ 3 + 142 * x ^ 2 - 25 * x - 67) * hx +
              (4 * x ^ 5 - 10 * x ^ 4 - 44 * x ^ 3 - 37 * x ^ 2 + 12 * x + 18) * hp
    have h39 : x ^ 39 = 3 * x ^ 5 + 4 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 4 * x + 2 :=
      calc
        _ = (7 * x ^ 5 + 8 * x ^ 4 + 6 * x ^ 3 + 6 * x ^ 2 + 10 * x + 3) ^ 2 * x := by
          rw [← h19]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (49 * x ^ 5 + 112 * x ^ 4 + 99 * x ^ 3 + 68 * x ^ 2 + 173 * x + 157) * hx +
              (-21 * x ^ 5 - 40 * x ^ 4 - 21 * x ^ 3 - 29 * x ^ 2 - 61 * x - 43) * hp
    have h78 : x ^ 78 = 6 * x ^ 5 + 4 * x ^ 4 + 10 * x ^ 3 + 7 * x ^ 2 + x + 6 :=
      calc
        _ = (3 * x ^ 5 + 4 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 4 * x + 2) ^ 2 := by
          rw [← h39];
          ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (9 * x ^ 4 + 24 * x ^ 3 + 19 * x ^ 2 + 4 * x + 25) * hx +
              (3 * x ^ 5 - 4 * x ^ 4 - 7 * x ^ 3 - 4 * x ^ 2 - 2 * x - 7) * hp
    have h157 : x ^ 157 = 3 * x ^ 5 + 9 * x ^ 4 + 10 * x ^ 3 + 3 * x ^ 2 + 6 * x + 5 :=
      calc
        _ = (6 * x ^ 5 + 4 * x ^ 4 + 10 * x ^ 3 + 7 * x ^ 2 + x + 6) ^ 2 * x := by
          rw [← h78];
          ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (36 * x ^ 5 + 48 * x ^ 4 + 100 * x ^ 3 + 116 * x ^ 2 + 68 * x + 68) * hx +
              (-10 * x ^ 5 - 17 * x ^ 4 - 31 * x ^ 3 - 37 * x ^ 2 - 22 * x - 19) * hp
    have h314 : x ^ 314 = x ^ 5 + 3 * x ^ 4 + 7 * x ^ 3 + 10 * x ^ 2 + 10 * x + 5 :=
      calc
        _ = (3 * x ^ 5 + 9 * x ^ 4 + 10 * x ^ 3 + 3 * x ^ 2 + 6 * x + 5) ^ 2 := by
          rw [← h157]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (9 * x ^ 4 + 54 * x ^ 3 + 132 * x ^ 2 + 144 * x + 58) * hx +
              (4 * x ^ 5 + 7 * x ^ 4 - 15 * x ^ 3 - 44 * x ^ 2 - 40 * x - 14) * hp
    have h629 : x ^ 629 = x ^ 3 + x ^ 2 + 2 * x + 3 :=
      calc
        _ = (x ^ 5 + 3 * x ^ 4 + 7 * x ^ 3 + 10 * x ^ 2 + 10 * x + 5) ^ 2 * x := by
          rw [← h314]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (x ^ 5 + 6 * x ^ 4 + 22 * x ^ 3 + 56 * x ^ 2 + 107 * x + 153) * hx +
              (14 * x ^ 5 + 7 * x ^ 4 + 7 * x ^ 3 - 16 * x ^ 2 - 41 * x - 42) * hp
    have h1258 : x ^ 1258 = 2 * x ^ 5 + 4 * x ^ 4 + 10 * x ^ 3 + 10 * x ^ 2 + 6 :=
      calc
        _ = (x ^ 3 + x ^ 2 + 2 * x + 3) ^ 2 := by rw [← h629]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (1) * hx + (x) * hp
    have h2516 : x ^ 2516 = 6 * x ^ 5 + 3 * x ^ 4 + 9 * x ^ 3 + 3 * x ^ 2 + 4 :=
      calc
        _ = (2 * x ^ 5 + 4 * x ^ 4 + 10 * x ^ 3 + 10 * x ^ 2 + 6) ^ 2 := by rw [← h1258]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (4 * x ^ 4 + 16 * x ^ 3 + 52 * x ^ 2 + 104 * x + 128) * hx +
              (10 * x ^ 5 - x ^ 4 + x ^ 3 - 13 * x ^ 2 - 40 * x - 32) * hp
    have h5032 : x ^ 5032 = x ^ 5 + 3 * x ^ 4 + 4 * x ^ 3 + 2 * x ^ 2 + 7 * x + 6 :=
      calc
        _ = (6 * x ^ 5 + 3 * x ^ 4 + 9 * x ^ 3 + 3 * x ^ 2 + 4) ^ 2 := by rw [← h2516]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (36 * x ^ 4 + 36 * x ^ 3 + 81 * x ^ 2 + 54 * x + 18) * hx +
              (x ^ 5 - 12 * x ^ 4 - 11 * x ^ 3 - 25 * x ^ 2 - 17 * x - 4) * hp
    have h10065 : x ^ 10065 = 6 * x ^ 5 + 6 * x ^ 4 + 3 * x ^ 3 + 3 * x ^ 2 + 10 * x + 2 :=
      calc
        _ = (x ^ 5 + 3 * x ^ 4 + 4 * x ^ 3 + 2 * x ^ 2 + 7 * x + 6) ^ 2 * x := by
          rw [← h5032]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (x ^ 5 + 6 * x ^ 4 + 16 * x ^ 3 + 22 * x ^ 2 + 26 * x + 47) * hx +
              (5 * x ^ 5 - x ^ 4 - x ^ 2 - 9 * x - 13) * hp
    have h20131 : x ^ 20131 = 4 * x ^ 5 + 2 * x ^ 4 + 4 * x ^ 3 + 10 * x ^ 2 + 8 * x + 7 :=
      calc
        _ = (6 * x ^ 5 + 6 * x ^ 4 + 3 * x ^ 3 + 3 * x ^ 2 + 10 * x + 2) ^ 2 * x := by
          rw [← h10065]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (36 * x ^ 5 + 72 * x ^ 4 + 36 * x ^ 3 + 129 * x + 126) * hx +
              (-20 * x ^ 5 - 28 * x ^ 4 - 9 * x ^ 2 - 47 * x - 35) * hp
    have h40262 : x ^ 40262 = 6 * x ^ 5 + 6 * x ^ 4 + 5 * x ^ 3 + 9 * x ^ 2 + 3 * x + 2 :=
      calc
        _ = (4 * x ^ 5 + 2 * x ^ 4 + 4 * x ^ 3 + 10 * x ^ 2 + 8 * x + 7) ^ 2 := by
          rw [← h20131]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (16 * x ^ 4 + 16 * x ^ 3 + 20 * x ^ 2 + 80 * x + 100) * hx +
              (6 * x ^ 5 + 2 * x ^ 4 + 13 * x ^ 3 + 5 * x ^ 2 - 21 * x - 23) * hp
    have h80525 : x ^ 80525 = 1 :=
      calc
        _ = (6 * x ^ 5 + 6 * x ^ 4 + 5 * x ^ 3 + 9 * x ^ 2 + 3 * x + 2) ^ 2 * x := by
          rw [← h40262]; ring
        _ = _ := by
          dsimp only [hor] at hx;
          linear_combination
            (36 * x ^ 5 + 72 * x ^ 4 + 60 * x ^ 3 + 96 * x ^ 2 + 109 * x + 18) * hx +
              (-14 * x ^ 5 - 20 * x ^ 4 - 21 * x ^ 3 - 35 * x ^ 2 - 31 * x - 5) * hp
    have h161051 : x ^ 161051 = x :=
      calc
        _ = (1) ^ 2 * x := by rw [← h80525]; ring
        _ = _ := by dsimp only [hor] at hx; linear_combination (0) * hx + (0) * hp
    exact h161051
  obtain ⟨g, H, F⟩ := frob 11 (sepFld _ (by decide +kernel)) 5 pow;
  have c : (gact g).support.card = 5 := H.trans (by decide +kernel);
  exact
    ⟨_, ⟨g, rfl⟩,
      orderOf_eq_prime F
        (fun id ↦ by rw [id, Equiv.Perm.support_one, Finset.card_empty] at c; contradiction),
      c⟩

private lemma swapElt : ∃ h ∈ gact.range, h.IsSwap := by
  obtain ⟨g, H, _⟩ := frob 311 (sepFld _ (by decide +kernel)) 0 (fun _ _ _ x _ ↦ by simp);
  exact ⟨_, ⟨g, rfl⟩, Equiv.Perm.card_support_eq_two.mp (H.trans (by decide +kernel))⟩

private lemma noFixed (j : Pt) : ∃ h ∈ gact.range, h j ≠ j := by
  classical
  by_contra! H; let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field zSep
  obtain ⟨x, hx⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (w j)).mpr
      (fun g ↦ (eqAct g j).symm.trans (congrArg w (H (gact g) ⟨g, rfl⟩)))
  have h : aeval (w j) f = 0 := (mem_rootSet.mp (label j).property).2; rw [← hx, hEval] at h;
  have a : hor x = 0 :=
    (algebraMap ℚ L).injective
      (by simpa only [hor, map_add, map_pow, map_ofNat, map_zero] using h);
  dsimp only [hor] at a;
  nlinarith [sq_nonneg (x ^ 3), sq_nonneg (x ^ 2 - 1), sq_nonneg (x + 1 / 4)]

private lemma full : gact.range = ⊤ := by
  classical
  let H := gact.range; obtain ⟨y, hy, o, c⟩ := longCycle;
  obtain ⟨s, hs, i, j, ij, sw⟩ := swapElt
  have cyc :=
    Equiv.Perm.isCycle_of_prime_order (o ▸ (by decide : Nat.Prime 5)) (by rw [c, o]; decide)
  have cc : y.supportᶜ.card = 1 := by rw [Finset.card_compl, c]; rfl
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp cc;
  have moved (j : Pt) : y j ≠ j ↔ j ≠ a := by
    rw [← Equiv.Perm.mem_support, ← Finset.notMem_compl, ha, Finset.mem_singleton]
  obtain ⟨g, hg, gn⟩ := noFixed a;
  have trans (u : Pt) : ∃ q ∈ H, q a = u := by
    by_cases au : u = a
    · exact ⟨1, H.one_mem, au.symm⟩
    · obtain ⟨k, h⟩ := cyc.exists_pow_eq ((moved _).mpr gn) ((moved _).mpr au);
      exact ⟨y ^ k * g, H.mul_mem (H.pow_mem hy _) hg, h⟩
  let b := g a; have yfix : y a = a := by by_contra h; exact ((moved _).mp h) rfl
  have pair (u v : Pt) (ne : u ≠ v) : ∃ q ∈ H, q a = u ∧ q b = v := by
    obtain ⟨h, hh, ah⟩ := trans u;
    have hn : h.symm v ≠ a := by intro e; apply ne; rw [← ah, ← e, h.apply_symm_apply]
    obtain ⟨k, hk⟩ := cyc.exists_pow_eq ((moved _).mpr gn) ((moved _).mpr hn);
    refine ⟨h * y ^ k, H.mul_mem hh (H.pow_mem hy _), ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self yfix, ah]
    · rw [Equiv.Perm.mul_apply, hk, h.apply_symm_apply]
  apply top_unique; rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le];
  rintro u ⟨v, w, vw, rfl⟩
  obtain ⟨g1, h1, s1, s2⟩ := pair i j ij; obtain ⟨g2, h2, t1, t2⟩ := pair v w vw
  let h := g2 * g1⁻¹; have hh : h ∈ H := H.mul_mem h2 (H.inv_mem h1);
  have hi : h i = v := by
    rw [← s1]; change g2 (g1.symm (g1 a)) = v;
    rw [g1.symm_apply_apply, t1]
  have hj : h j = w := by
    rw [← s2]; change g2 (g1.symm (g1 b)) = w;
    rw [g1.symm_apply_apply, t2]
  have conj : h * s * h⁻¹ = Equiv.swap v w := by
    rw [sw, ← hi, ← hj]; ext x;
    by_cases A : x = h i <;> by_cases B : x = h j <;>
      simp_all [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]
  exact conj ▸ H.mul_mem (H.mul_mem hh hs) (H.inv_mem hh)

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
  simp only [zMap, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at fsplit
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

private lemma noDup : (allPerms 6).Nodup := by
  apply Multiset.coe_nodup.mp;
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp;
  change (allPerms 6).toFinset.card = (allPerms 6).length;
  rw [allPerms_finset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide +kernel

private noncomputable abbrev dstab : Subgroup (Equiv.Perm Pt) :=
  { carrier := {g | shift g (pats 0) = pats 0},
    one_mem' := by
      change (Equiv.refl Pt).finsetCongr.finsetCongr.finsetCongr _ = _;
      simp only [Equiv.finsetCongr_refl]; rfl,
    mul_mem' := by
      intro a b ha hb; change shift (a * b) _ = _;
      rw [shifts, show shift b (pats 0) = pats 0 from hb,
        show shift a (pats 0) = pats 0 from ha],
    inv_mem' := by
      intro a ha; apply (shift a).injective;
      change shift a (shift a⁻¹ (pats 0)) = shift a (pats 0);
      rw [← shifts, mul_inv_cancel, show shift a (pats 0) = pats 0 from ha];
      change (Equiv.refl Pt).finsetCongr.finsetCongr.finsetCongr _ = _;
      simp only [Equiv.finsetCongr_refl]; rfl }

private lemma allCount (H : Subgroup (Equiv.Perm Pt)) (test : Equiv.Perm Pt → Bool)
    (A : ∀ g, test g = true ↔ g ∈ H) : Nat.card H = ((allPerms 6).filter test).length := by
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
    Module.finrank ℚ K * Nat.card K.fixingSubgroup = 720 := by
  have h := IntermediateField.finrank_fixedField_eq_card K.fixingSubgroup;
  rw [IsGalois.fixedField_fixingSubgroup] at h; rw [← h, Module.finrank_mul_finrank, degreeL];
  decide

private lemma st_count : Nat.card dstab = 120 := by
  rw [allCount dstab (fun g ↦ decide (shift g (pats 0) = pats 0))
      (fun _ ↦ decide_eq_true_iff)];
  decide +kernel

private lemma degreeK : Module.finrank ℚ K = 6 := by
  have H := rank_eq K;
  rw [st_eq, same_card, st_count] at H; omega

private lemma rpFormula (R : Type*) [CommRing R] :
    RP R =
      X ^ 6 - 762 * X ^ 5 + 219399 * X ^ 4 - 29050922 * X ^ 3 + 1669759125 * X ^ 2 -
          25197287451 * X -
        557365951061 :=
  by
  dsimp only [RP, target, enc];
  simp only [Polynomial.map_add, Polynomial.map_mul, map_X, C_1, C_neg, C_ofNat,
    Polynomial.map_zero, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_one];
  ring

private lemma RPmon (R : Type*) [CommRing R] [Nontrivial R] : (RP R).Monic := by
  rw [rpFormula]; monicity!

private lemma RPdeg (R : Type*) [CommRing R] [Nontrivial R] : (RP R).natDegree = 6 := by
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
  X ^ 6 + X ^ 4 + X ^ 2 + X + 1

private lemma irrfac2x0 : Irreducible fac2x0 := by
  let G := fac2x0; have D : G.natDegree = 6 := by dsimp [G, fac2x0]; compute_degree!
  have primeEq : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  let x := AdjoinRoot.root G;
  have hp : (2 : AdjoinRoot G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.mk G) primeEq
  have hx : x ^ 6 + x ^ 4 + x ^ 2 + x + 1 = 0 := by
    have H := AdjoinRoot.mk_self (f := G);
    change AdjoinRoot.mk G (X ^ 6 + X ^ 4 + X ^ 2 + X + 1) = 0 at H;
    simpa only [map_add, map_pow, map_mul, map_ofNat, map_one, AdjoinRoot.mk_X] using H
  have h2 : x ^ 2 = x ^ 2 :=
    calc
      _ = (x) ^ 2 := by ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h4 : x ^ 4 = x ^ 4 :=
    calc
      _ = (x ^ 2) ^ 2 := by rw [← h2]; ring
      _ = _ := by linear_combination (0) * hx + (0) * hp
  have h8 : x ^ 8 = x ^ 3 + x + 1 :=
    calc
      _ = (x ^ 4) ^ 2 := by rw [← h4]; ring
      _ = _ := by linear_combination (x ^ 2 - 1) * hx + (-x ^ 3) * hp
  have h16 : x ^ 16 = x ^ 4 + x :=
    calc
      _ = (x ^ 3 + x + 1) ^ 2 := by rw [← h8]; ring
      _ = _ := by linear_combination (1) * hx + (x ^ 3) * hp
  have h32 : x ^ 32 = x ^ 3 + x ^ 2 + x + 1 :=
    calc
      _ = (x ^ 4 + x) ^ 2 := by rw [← h16]; ring
      _ = _ := by linear_combination (x ^ 2 - 1) * hx + (x ^ 5 - x ^ 3) * hp
  have h64 : x ^ 64 = x :=
    calc
      _ = (x ^ 3 + x ^ 2 + x + 1) ^ 2 := by rw [← h32]; ring
      _ = _ := by linear_combination (1) * hx + (x ^ 5 + x ^ 4 + 2 * x ^ 3 + x ^ 2) * hp
  apply
    (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [D]; decide : 0 < G.natDegree)).mpr;
  rw [Nat.card_zmod, D]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub, map_pow, AdjoinRoot.mk_X];
    exact sub_eq_zero.mpr h64
  · intro m hm ne;
    have cases : m = 1 ∨ m = 2 ∨ m = 3 := by
      have pos := Nat.pos_of_dvd_of_pos hm (by decide : 0 < 6);
      have le := Nat.le_of_dvd (by decide : 0 < 6) hm; interval_cases m <;> norm_num at *
    rcases cases with rfl | rfl | rfl
    · apply copCong (b := (X ^ 2 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 2 - x) - (x ^ 2 - x) = 0; rw [h2]; ring
      · refine ⟨1, X ^ 4 + X ^ 3 + 1, ?_⟩;
        change (1) * (X ^ 6 + X ^ 4 + X ^ 2 + X + 1) + (X ^ 4 + X ^ 3 + 1) * (X ^ 2 - X) = 1;
        linear_combination (X ^ 6 + X ^ 2) * primeEq
    · apply copCong (b := (X ^ 4 - X))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_pow, AdjoinRoot.mk_X];
        change (x ^ 4 - x) - (x ^ 4 - x) = 0; rw [h4]; ring
      · refine ⟨X ^ 3 + X + 1, X ^ 5, ?_⟩;
        change (X ^ 3 + X + 1) * (X ^ 6 + X ^ 4 + X ^ 2 + X + 1) + (X ^ 5) * (X ^ 4 - X) = 1;
        linear_combination (X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * primeEq
    · apply copCong (b := (X ^ 3 + 1))
      · apply AdjoinRoot.mk_eq_zero.mp;
        simp only [map_sub, map_add, map_pow, map_one, AdjoinRoot.mk_X];
        change (x ^ 8 - x) - (x ^ 3 + 1) = 0; rw [h8]; ring
      · refine ⟨X, X ^ 4 + X ^ 2 + X + 1, ?_⟩;
        change
          (X) * (X ^ 6 + X ^ 4 + X ^ 2 + X + 1) + (X ^ 4 + X ^ 2 + X + 1) * (X ^ 3 + 1) = 1;
        linear_combination (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * primeEq

private lemma reduction2 : RP (ZMod 2) = fac2x0 := by
  rw [rpFormula]
  have hp : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 2) 2, show (2 : ZMod 2) = 0 by decide, C_0]
  dsimp only [fac2x0];
  linear_combination
    (-381 * X ^ 5 + 109699 * X ^ 4 - 14525461 * X ^ 3 + 834879562 * X ^ 2 - 12598643726 * X -
        278682975531) *
      hp

private noncomputable abbrev fac311x0 : (ZMod 311)[X] :=
  X ^ 2 + 26 * X + 84

private lemma irrfac311x0 : Irreducible fac311x0 := by
  have D : fac311x0.natDegree = 2 := by dsimp [fac311x0]; compute_degree!
  apply
    (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [D])
        (by rw [D]; decide)).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]; intro x h;
  have nz : fac311x0 ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [D]; decide : 0 < fac311x0.natDegree);
  have h' := fac311x0.isRoot_of_mem_roots h; rw [IsRoot.def] at h';
  have n : ∀ y : ZMod 311, y ^ 2 + 26 * y + 84 ≠ 0 := by decide +kernel
  exact n x (by simpa [fac311x0] using h')

private noncomputable abbrev fac311x1 : (ZMod 311)[X] :=
  X ^ 2 + 222 * X + 99

private lemma irrfac311x1 : Irreducible fac311x1 := by
  have D : fac311x1.natDegree = 2 := by dsimp [fac311x1]; compute_degree!
  apply
    (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [D])
        (by rw [D]; decide)).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]; intro x h;
  have nz : fac311x1 ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [D]; decide : 0 < fac311x1.natDegree);
  have h' := fac311x1.isRoot_of_mem_roots h; rw [IsRoot.def] at h';
  have n : ∀ y : ZMod 311, y ^ 2 + 222 * y + 99 ≠ 0 := by decide +kernel
  exact n x (by simpa [fac311x1] using h')

private noncomputable abbrev fac311x2 : (ZMod 311)[X] :=
  X ^ 2 + 234 * X + 223

private lemma irrfac311x2 : Irreducible fac311x2 := by
  have D : fac311x2.natDegree = 2 := by dsimp [fac311x2]; compute_degree!
  apply
    (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [D])
        (by rw [D]; decide)).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]; intro x h;
  have nz : fac311x2 ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [D]; decide : 0 < fac311x2.natDegree);
  have h' := fac311x2.isRoot_of_mem_roots h; rw [IsRoot.def] at h';
  have n : ∀ y : ZMod 311, y ^ 2 + 234 * y + 223 ≠ 0 := by decide +kernel
  exact n x (by simpa [fac311x2] using h')

private lemma reduction311 : RP (ZMod 311) = fac311x0 * fac311x1 * fac311x2 := by
  rw [rpFormula]
  have hp : (311 : (ZMod 311)[X]) = 0 := by
    rw [← C_ofNat (R := ZMod 311) 311, show (311 : ZMod 311) = 0 by decide, C_0]
  dsimp only [fac311x0, fac311x1, fac311x2];
  linear_combination
    (-4 * X ^ 5 + 499 * X ^ 4 - 98138 * X ^ 3 + 5348736 * X ^ 2 - 81041691 * X - 1792179439) *
      hp

private def reps : Id → Equiv.Perm Pt :=
  ![1, Equiv.swap 4 5, Equiv.swap 3 4, Equiv.swap 3 5 * Equiv.swap 3 4,
    Equiv.swap 4 3 * Equiv.swap 3 5, Equiv.swap 3 5]

private lemma reps_ok (j : Id) : shift (reps j) (pats 0) = pats j :=
  (by decide +kernel : ∀ j : Id, shift (reps j) (pats 0) = pats j) j

private lemma conjugates (j : Id) : ∃ g : Gal(L/ℚ), g (valR 0) = valR j := by
  obtain ⟨g, e⟩ := gall.surjective (reps j); refine ⟨g, ?_⟩;
  rw [val_shift, show gact g = reps j from e, reps_ok]

private lemma faithful (g : Equiv.Perm Pt) (H : ∀ j : Id, shift g (pats j) = pats j) :
    g = 1 := by
  have chk :
    ((allPerms 6).filter (fun q ↦ decide (∀ j : Id, shift q (pats j) = pats j))).length = 1 :=
    by decide +kernel
  have one : ∀ j : Id, shift (1 : Equiv.Perm Pt) (pats j) = pats j := by decide +kernel
  have W : g ∈ allPerms 6 :=
    List.mem_toFinset.mp (by rw [allPerms_finset]; exact Finset.mem_univ _)
  have U : (1 : Equiv.Perm Pt) ∈ allPerms 6 :=
    List.mem_toFinset.mp (by rw [allPerms_finset]; exact Finset.mem_univ _)
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp chk
  let l := (allPerms 6).filter (fun q ↦ decide (∀ j : Id, shift q (pats j) = pats j));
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

private noncomputable abbrev A :=
  IntermediateField.adjoin ℚ {w 0}

private noncomputable abbrev ptstab :=
  MulAction.stabilizer (Equiv.Perm Pt) (0 : Pt)

private lemma ptFix : A.fixingSubgroup = ptstab.comap gact := by
  ext g;
  rw [fixing, ← eqAct, w_inj.eq_iff]; rfl

private lemma ptDegree : Module.finrank ℚ A = 6 := by
  have H := rank_eq A;
  rw [ptFix, same_card,
    allCount ptstab (fun g ↦ decide (g 0 = 0)) (fun _ ↦ decide_eq_true_iff)] at H;
  have q : ((allPerms 6).filter (fun g ↦ decide (g 0 = 0))).length = 120 := by decide +kernel
  rw [q] at H; omega

private lemma intersection : Nat.card (ptstab ⊓ dstab : Subgroup (Equiv.Perm Pt)) = 20 := by
  rw [allCount (ptstab ⊓ dstab) (fun g ↦ decide (g 0 = 0 ∧ shift g (pats 0) = pats 0))
      (fun _ ↦ decide_eq_true_iff)];
  decide +kernel

private lemma compos : Module.finrank ℚ (↥(A ⊔ K)) = 36 := by
  have h := rank_eq (A ⊔ K);
  rw [IntermediateField.fixingSubgroup_sup, st_eq, ptFix, ← Subgroup.comap_inf, same_card,
    intersection] at h;
  omega

private lemma root_normal : IntermediateField.normalClosure ℚ A L = ⊤ := by
  let N := IntermediateField.normalClosure ℚ A L;
  have included (i : Pt) : w i ∈ N := by
    obtain ⟨g, e⟩ := gall.surjective (Equiv.swap 0 i);
    apply (g.toAlgHom.comp A.val).fieldRange_le_normalClosure;
    refine ⟨⟨w 0, IntermediateField.mem_adjoin_simple_self ℚ (w 0)⟩, ?_⟩; change g (w 0) = _;
    rw [← eqAct, show gact g = Equiv.swap 0 i from e, Equiv.swap_apply_left]
  change N = ⊤; rw [← IsGalois.fixedField_fixingSubgroup N];
  rw [← IntermediateField.fixedField_bot (F := ℚ) (E := L)];
  apply congrArg IntermediateField.fixedField; apply (Subgroup.eq_bot_iff_forall _).mpr;
  intro g hg; apply g_inj; rw [map_one]; apply Equiv.ext; intro j; change gact g j = j;
  apply w_inj; rw [eqAct];
  exact (IntermediateField.mem_fixingSubgroup_iff N g).mp hg _ (included j)

open NumberField.ComplexEmbedding NumberField.InfinitePlace
private instance numberK : NumberField (↥K) :=
  NumberField.of_module_finite ℚ _

private instance numberA : NumberField (↥A) :=
  NumberField.of_module_finite ℚ _

open scoped Classical in
private lemma signature {y : Id → L} (inj : Function.Injective y)
    (orb : ∀ i, ∃ g : Gal(L/ℚ), g (y 0) = y i) (K : IntermediateField ℚ L) [NumberField (↥K)]
    (kdef : K = IntermediateField.adjoin ℚ {y 0}) (degree : Module.finrank ℚ K = 6)
    (φ : L →+* ℂ) (γ : Gal(L/ℚ)) (cg : IsConj φ γ) (m : ℕ)
    (count : (Finset.univ.filter (fun j ↦ γ (y j) = y j)).card = m) : nrRealPlaces K = m := by
  classical
  choose g h using orb;
  let psi (j : Id) : K →+* ℂ := (φ.comp (g j).toRingHom).comp K.val.toRingHom
  have mem : y 0 ∈ K := kdef ▸ IntermediateField.mem_adjoin_simple_self ℚ (y 0);
  let x : K := ⟨_, mem⟩
  have val (j : Id) : psi j x = φ (y j) := congrArg φ (h j)
  have inject : Function.Injective psi := by
    intro i j e; apply inj; apply φ.injective;
    rw [← val, ← val, e]
  let e :=
    Equiv.ofBijective psi
      ((Fintype.bijective_iff_injective_and_card psi).mpr
        ⟨inject, by rw [Fintype.card_fin, Embeddings.card, degree]⟩)
  have real (j : Id) : γ (y j) = y j ↔ IsReal (psi j) := by
    rw [NumberField.ComplexEmbedding.isReal_iff]; constructor
    · intro H;
      have atx : conjugate (psi j) x = psi j x := by
        change star (psi j x) = psi j x;
        rw [val, ← cg.eq, H]
      apply (RingHom.equivRatAlgHom (↥K) ℂ).injective
      subst K;
      apply (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ (y 0))).algHom_ext
      rw [IntermediateField.adjoin.powerBasis_gen]; exact atx
    · intro H; have h := RingHom.congr_fun H x; change star (psi j x) = psi j x at h;
      rw [val, ← cg.eq] at h; exact φ.injective h
  rw [← card_real_embeddings, ← Nat.card_eq_fintype_card];
  have q :=
    Nat.card_congr
      (e.subtypeEquiv (p := fun j ↦ γ (y j) = y j) (q := fun ψ ↦
        NumberField.ComplexEmbedding.IsReal ψ) real);
  rw [← q, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact count

set_option maxHeartbeats 2000000 in -- Check the fixed partitions for the conjugation involution.
private lemma signatures :
    nrRealPlaces A = 0 ∧ nrComplexPlaces A = 3 ∧ nrRealPlaces K = 4 ∧ nrComplexPlaces K = 1 := by
  classical
  let φ : L →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  obtain ⟨g, h⟩ :=
    exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (conjugate φ) (Subsingleton.elim ..);
  let γ := g.symm; have cg : IsConj φ γ := h.symm
  have no (i : Pt) : γ (w i) ≠ w i := by
    intro eq; have E := cg.eq (w i); rw [eq] at E
    have im : (φ (w i)).im = 0 := Complex.conj_eq_iff_im.mp E.symm;
    have re : ((φ (w i)).re : ℂ) = φ (w i) := Complex.ext rfl (by simp [im])
    have e : hor (w i) = 0 := by
      rw [← hEval (R := ℚ)];
      exact (mem_rootSet.mp (label i).property).2
    have v := congrArg φ e;
    rw [show φ (hor (w i)) = hor (φ (w i)) by simp [hor, map_ofNat], map_zero, ← re] at v
    have V : hor (φ (w i)).re = 0 := by dsimp only [hor] at v ⊢; exact_mod_cast v
    dsimp only [hor] at V; let r : ℝ := (φ (w i)).re; change r ^ 6 + r ^ 4 + r + 3 = 0 at V;
    nlinarith [sq_nonneg (r ^ 3), sq_nonneg (r ^ 2 - 1), sq_nonneg (r + 1 / 4)]
  have a : nrRealPlaces A = 0 :=
    signature w_inj
      (fun i ↦ by
        obtain ⟨g, e⟩ := gall.surjective (Equiv.swap 0 i); refine ⟨g, ?_⟩;
        rw [← eqAct, show gact g = Equiv.swap 0 i from e, Equiv.swap_apply_left])
      A rfl ptDegree φ γ cg _ (by simp [no])
  have γ2 : ∀ i : Pt, (gact γ) ((gact γ) i) = i := fun i ↦
    w_inj (by rw [eqAct, eqAct, isConj_apply_apply cg])
  have γf : ∀ i : Pt, gact γ i ≠ i := fun i e ↦ no i ((eqAct γ i).symm.trans (congrArg w e))
  have h :
    ∀ t ∈ allPerms 6,
      (∀ i : Pt, t (t i) = i) →
        (∀ i : Pt, t i ≠ i) →
          (Finset.univ.filter (fun j : Id ↦ shift t (pats j) = pats j)).card = 4 :=
    by decide +kernel
  have m : gact γ ∈ allPerms 6 :=
    List.mem_toFinset.mp (by rw [allPerms_finset]; exact Finset.mem_univ _)
  have count : (Finset.univ.filter (fun j ↦ γ (valR j) = valR j)).card = 4 := by
    convert h _ m γ2 γf using 2; ext j;
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_shift, eq_design]
  have b := signature allDistinct conjugates K rfl degreeK φ γ cg 4 count
  have ha := card_add_two_mul_card_eq_rank A; have hb := card_add_two_mul_card_eq_rank K;
  rw [a, ptDegree] at ha; rw [b, degreeK] at hb; exact ⟨a, by omega, b, by omega⟩

private lemma noniso : IsEmpty (A ≃ₐ[ℚ] K) := by
  classical
  constructor; intro e;
  let f : (A →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := fun g ↦ g.comp e.symm.toRingHom, invFun := fun g ↦ g.comp e.toRingHom,
      left_inv := fun _ ↦ by ext x; simp, right_inv := fun _ ↦ by ext x; simp }
  have G :=
    Fintype.card_congr
      (f.subtypeEquiv (p := fun g ↦ NumberField.ComplexEmbedding.IsReal g) (q := fun g ↦
        NumberField.ComplexEmbedding.IsReal g)
        (fun g ↦ (isReal_comp_iff (f := e.symm.toRingEquiv)).symm));
  rw [card_real_embeddings, card_real_embeddings, signatures.1, signatures.2.2.1] at G;
  contradiction

private noncomputable abbrev Fs2 : Fin 1 → (ZMod 2)[X] :=
  ![fac2x0]

private lemma reduced2 :
    Function.Injective Fs2 ∧
      (∀ i : Fin 1,
          (Fs2 i).Monic ∧ Irreducible (Fs2 i) ∧ (Fs2 i).natDegree = (![6] : Fin 1 → ℕ) i) ∧
        RP (ZMod 2) = ∏ i : Fin 1, Fs2 i ∧ (RP (ZMod 2)).Separable := by
  have inj : Function.Injective Fs2 := by intro i j _; exact Subsingleton.elim ..
  have cert (i : Fin 1) :
    (Fs2 i).Monic ∧ Irreducible (Fs2 i) ∧ (Fs2 i).natDegree = (![6] : Fin 1 → ℕ) i := by
    fin_cases i
    · exact
        ⟨by change fac2x0.Monic; dsimp [fac2x0]; monicity!, irrfac2x0, by
          change fac2x0.natDegree = 6; dsimp [fac2x0]; compute_degree!⟩
  have eq : RP (ZMod 2) = ∏ i : Fin 1, Fs2 i := by
    rw [reduction2];
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]; change _ = fac2x0; rfl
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

private noncomputable abbrev Fs311 : Fin 3 → (ZMod 311)[X] :=
  ![fac311x0, fac311x1, fac311x2]

private lemma reduced311 :
    Function.Injective Fs311 ∧
      (∀ i : Fin 3,
          (Fs311 i).Monic ∧
            Irreducible (Fs311 i) ∧ (Fs311 i).natDegree = (![2, 2, 2] : Fin 3 → ℕ) i) ∧
        RP (ZMod 311) = ∏ i : Fin 3, Fs311 i ∧ (RP (ZMod 311)).Separable := by
  have inj : Function.Injective Fs311 := by
    intro i j H
    let key (x : (ZMod 311)[X]) : Fin 3 → ZMod 311 := fun k ↦ x.coeff k.val
    let cols : Fin 3 → Fin 3 → ZMod 311 := ![![84, 26, 1], ![99, 222, 1], ![223, 234, 1]]
    have h : ∀ i, key (Fs311 i) = cols i := by
      intro i; funext j;
      fin_cases i <;> fin_cases j <;>
        norm_num [key, cols, Fs311, fac311x0, fac311x1, fac311x2, coeff_X_pow, coeff_one,
          coeff_X, coeff_ofNat_mul, coeff_C, ← C_ofNat]
    apply (show Function.Injective cols by decide +kernel); rw [← h, ← h, H]
  have cert (i : Fin 3) :
    (Fs311 i).Monic ∧
      Irreducible (Fs311 i) ∧ (Fs311 i).natDegree = (![2, 2, 2] : Fin 3 → ℕ) i := by
    fin_cases i
    · exact
        ⟨by change fac311x0.Monic; dsimp [fac311x0]; monicity!, irrfac311x0, by
          change fac311x0.natDegree = 2; dsimp [fac311x0]; compute_degree!⟩
    · exact
        ⟨by change fac311x1.Monic; dsimp [fac311x1]; monicity!, irrfac311x1, by
          change fac311x1.natDegree = 2; dsimp [fac311x1]; compute_degree!⟩
    · exact
        ⟨by change fac311x2.Monic; dsimp [fac311x2]; monicity!, irrfac311x2, by
          change fac311x2.natDegree = 2; dsimp [fac311x2]; compute_degree!⟩
  have eq : RP (ZMod 311) = ∏ i : Fin 3, Fs311 i := by
    rw [reduction311];
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one];
    change _ = fac311x0 * (fac311x1 * (fac311x2)); ring
  refine ⟨inj, cert, eq, ?_⟩; rw [eq];
  apply
    Polynomial.separable_prod _ (fun i ↦ PerfectField.separable_of_irreducible (cert i).2.1);
  intro i j ne
  apply (cert i).2.1.coprime_iff_not_dvd.mpr; intro D;
  have e : Associated (Fs311 i) (Fs311 j) := (cert i).2.1.associated_of_dvd (cert j).2.1 D;
  exact
    ne
      (inj
        (eq_of_monic_of_dvd_of_natDegree_le (cert i).1 (cert j).1 D
            (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated e)).ge).symm)

private abbrev pairs :=
  (Finset.univ : Finset Pt).powersetCard 2

private abbrev matchings :=
  (pairs.powersetCard 3).filter (fun s ↦ (s.biUnion id).card = 6)

private abbrev partitions :=
  (matchings.powersetCard 5).filter (fun s ↦ (s.biUnion id).card = 15)

set_option maxHeartbeats 2000000 in -- Check that precisely six partitions cover all fifteen pairs.
private lemma sixPartitions : partitions = Finset.univ.image pats := by decide +kernel

end SexticTwinField
open SexticTwinField Polynomial IntermediateField NumberField.InfinitePlace

/-- **Two linearly disjoint sextic fields with the same normal closure.**

The roots of $X^6+X^4+X+3$ give six partitions of their fifteen pairs into five perfect
matchings. For each matching, add its three products of paired roots. Summing the cubes
of these five sums gives a new sextic generator. The original root field has signature
$(0,3)$ and the new field has signature $(4,1)$. The fields are not isomorphic and their
compositum has degree $36$. Both have the same normal closure, of degree $720$: a point
stabilizer and a partition stabilizer intersect in a subgroup of order $20$.

Source: Keith Conrad, [*Recognizing Galois Groups $S_n$ and $A_n$*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf#page=3),
Examples 1.1 and 2.3, pp. 1–3, give the polynomial and its symmetric Galois group.
The partition values, signatures, linear disjointness and compositum are derived here. -/
public theorem linearly_disjoint_sextic_twins_common_normal_closure :
    let f : ℚ[X] := X ^ 6 + X ^ 4 + X + 3;
    let L := f.SplittingField;
    let Pt := Fin 6
    let pairs := (Finset.univ : Finset Pt).powersetCard 2
    let matchings := (pairs.powersetCard 3).filter (fun s ↦ (s.biUnion id).card = 6)
    let partitions := (matchings.powersetCard 5).filter (fun s ↦ (s.biUnion id).card = 15)
    ∃ e : Pt ≃ f.rootSet L,
      ∃ d : Fin 6 → Finset (Finset (Finset Pt)),
        let z (j : Pt) : L := (e j).val
        let v (j : Fin 6) := ∑ s ∈ d j, (∑ h ∈ s, ∏ i ∈ h, z i) ^ 3
        let A := IntermediateField.adjoin ℚ {z 0};
        let K := IntermediateField.adjoin ℚ {v 0}
        let _ : NumberField (↥A) := NumberField.of_module_finite ℚ _
        let _ : NumberField (↥K) := NumberField.of_module_finite ℚ _
        partitions = Finset.univ.image d ∧
          Function.Injective v ∧
            (∀ π : Equiv.Perm Pt, ∃ g : L ≃ₐ[ℚ] L, ∀ j, g (z j) = z (π j)) ∧
              minpoly ℚ (v 0) =
                  X ^ 6 - 762 * X ^ 5 + 219399 * X ^ 4 - 29050922 * X ^ 3 +
                        1669759125 * X ^ 2 -
                      25197287451 * X -
                    557365951061 ∧
                Module.finrank ℚ A = 6 ∧
                  Module.finrank ℚ K = 6 ∧
                    nrRealPlaces A = 0 ∧
                      nrComplexPlaces A = 3 ∧
                        nrRealPlaces K = 4 ∧
                          nrComplexPlaces K = 1 ∧
                            IsEmpty (A ≃ₐ[ℚ] K) ∧
                              A.LinearDisjoint K ∧
                                Module.finrank ℚ (↥(A ⊔ K)) = 36 ∧
                                  Nat.card
                                        (A.fixingSubgroup ⊓ K.fixingSubgroup :
                                          Subgroup (L ≃ₐ[ℚ] L)) =
                                      20 ∧
                                    IntermediateField.normalClosure ℚ A L = ⊤ ∧
                                      IntermediateField.normalClosure ℚ K L = ⊤ ∧
                                        Module.finrank ℚ L = 720 := by
  intro f' L' Pt' pairs matchings partitions; refine ⟨label, pats, ?_⟩; intro z v A' K' _ _
  refine
    ⟨sixPartitions, allDistinct, ?_, minVal.trans (rpFormula ℚ), ptDegree, degreeK,
      signatures.1, signatures.2.1, signatures.2.2.1, signatures.2.2.2, noniso,
      IntermediateField.LinearDisjoint.of_finrank_sup ?_, compos, ?_, root_normal, val_normal,
      degreeL⟩
  · intro π; obtain ⟨g, e⟩ := gall.surjective π;
    exact
      ⟨g, fun i ↦
        (eqAct g i).symm.trans (congrArg w (congrArg (fun q : Equiv.Perm Pt ↦ q i) e))⟩
  · change Module.finrank ℚ (↥(A ⊔ K)) = Module.finrank ℚ A * Module.finrank ℚ K;
    rw [compos, ptDegree, degreeK]
  · change Nat.card (A.fixingSubgroup ⊓ K.fixingSubgroup : Subgroup (L ≃ₐ[ℚ] L)) = 20;
    rw [ptFix, st_eq, ← Subgroup.comap_inf, same_card, intersection]

/-- **The two prime reductions of the second sextic.**

At two the second sextic is irreducible. At 311 it is a product of three distinct
irreducible quadratics.

Source: Keith Conrad, [*Recognizing Galois Groups $S_n$ and $A_n$*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf#page=3),
Examples 1.1 and 2.3, pp. 1–3. The prime reductions of the resolvent are derived here. -/
public theorem prime_reductions_sextic_twin :
    let f : ℤ[X] :=
      X ^ 6 - 762 * X ^ 5 + 219399 * X ^ 4 - 29050922 * X ^ 3 + 1669759125 * X ^ 2 -
          25197287451 * X -
        557365951061
    (let P := f.map (Int.castRingHom (ZMod 2));
      P.Separable ∧
        ∃ q : Fin 1 → (ZMod 2)[X],
          Function.Injective q ∧
            (∀ j, (q j).Monic ∧ Irreducible (q j) ∧ (q j).natDegree = (![6] : Fin 1 → ℕ) j) ∧
              P = ∏ j, q j) ∧
      (let P := f.map (Int.castRingHom (ZMod 311));
      P.Separable ∧
        ∃ q : Fin 3 → (ZMod 311)[X],
          Function.Injective q ∧
            (∀ j,
                (q j).Monic ∧
                  Irreducible (q j) ∧ (q j).natDegree = (![2, 2, 2] : Fin 3 → ℕ) j) ∧
              P = ∏ j, q j) := by
  intro f; constructor
  · intro P; have eq : P = RP (ZMod 2) := by rw [rpFormula]; simp [P, f, Polynomial.map_ofNat]
    rw [eq]; obtain ⟨I, H, E, S⟩ := reduced2; exact ⟨S, Fs2, I, H, E⟩
  · intro P;
    have eq : P = RP (ZMod 311) := by rw [rpFormula]; simp [P, f, Polynomial.map_ofNat]
    rw [eq]; obtain ⟨I, H, E, S⟩ := reduced311; exact ⟨S, Fs311, I, H, E⟩

end MetaMathlibExt
