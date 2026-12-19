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
import Mathlib.Tactic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The projective six-root action of a rational sextic

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 8-3.
-/
open NumberField Module
namespace Polynomial

private noncomputable abbrev rat (F : ℤ[X]) :=
  F.map (Int.castRingHom ℚ)

private noncomputable abbrev modp (F : ℤ[X]) (p : ℕ) :=
  F.map (Int.castRingHom (ZMod p))

private noncomputable abbrev Rts (F : ℤ[X]) :=
  (rat F).rootSet (rat F).SplittingField

private noncomputable def act (F : ℤ[X]) : (rat F).Gal →* Equiv.Perm (Rts F) :=
  letI _triangularRootSplit :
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
                (∀ x, r x ∈ (modp F p).rootSet T) →
                  (∀ x, r (act F σ x) = (r x) ^ p) → C) :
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
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T
  obtain ⟨a, ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  let z : ZMod p →+* T := (algebraMap B T).comp e.symm.toRingHom
  let : Algebra (ZMod p) T := z.toAlgebra
  let fo := F.map (algebraMap ℤ (𝓞 L)); let m := Ideal.Quotient.mk Q
  have compat : fo.map m = (modp F p).map z := by
    simp only [fo, modp, map_map]; congr 1
    exact Subsingleton.elim _ _
  have equivL : fo.map (algebraMap (𝓞 L) L) = f.map (algebraMap ℚ L) := by
    simp only [fo, f, rat, map_map]; congr 1
  have spL : (fo.map (algebraMap (𝓞 L) L)).Splits := equivL ▸ SplittingField.splits f
  have spO :=
    spL.of_splits_algebraMap
      (by
        intro x hx; refine ⟨⟨x, F, hm, ?_⟩, rfl⟩
        have H := aeval_eq_zero_of_mem_rootSet hx
        simp only [fo, aeval_def, eval₂_map] at H ⊢; convert H using 2
        exact Subsingleton.elim _ _)
  have red : ((modp F p).map z).Splits := compat ▸ spO.map m
  have intg (x : Rts F) : IsIntegral ℤ x.val := by
    refine ⟨F, hm, ?_⟩; have H := aeval_eq_zero_of_mem_rootSet x.prop
    simp only [rat, aeval_def, eval₂_map] at H ⊢; convert H using 2
    exact Subsingleton.elim _ _
  let u (x : Rts F) : 𝓞 L := ⟨x.val, intg x⟩
  have inroot (x : Rts F) : u x ∈ fo.roots := by
    apply (mem_roots (hm.map _).ne_zero).mpr
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L); rw [map_zero]
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    change (fo.map (algebraMap (𝓞 L) L)).eval x.val = 0
    rw [equivL, eval_map]
    exact aeval_eq_zero_of_mem_rootSet x.2
  -- Good reduction makes the reductions of all the integral roots distinct.
  have mr := spO.roots_map_of_ne_zero (φ := m) ((hm.map _).map _).ne_zero
  have nod : (fo.roots.map m).Nodup := by rw [← mr, compat]; exact nodup_roots good.map
  have inj := (Multiset.nodup_map_iff_inj_on (nod.of_map m)).mp nod
  let r (x : Rts F) := m (u x)
  have ri : Function.Injective r := by
    intro x y eq
    exact Subtype.ext (congrArg (fun b : 𝓞 L => b.val) (inj _ (inroot x) _ (inroot y) eq))
  have memr (x : Rts F) : r x ∈ (modp F p).rootSet T := by
    rw [rootSet_def]; change r x ∈ (((modp F p).map z).roots.toFinset : Finset T)
    rw [Multiset.mem_toFinset, ← compat, mr]
    exact Multiset.mem_map.mpr ⟨_, inroot x, rfl⟩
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
      (fun y hy => by obtain ⟨x, h⟩ := onto ⟨y, hy⟩; exact ⟨x, congrArg Subtype.val h⟩)
      memr
  intro x
  have cp : u (act F σ x) = a.val • u x := by
    apply Subtype.ext
    exact Gal.galActionHom_restrict f L a.val x
  change m (u (act F σ x)) = _; rw [cp]
  have he := Ideal.Quotient.stabilizerHom_apply Q P G a (u x)
  rw [ha] at he
  exact he.symm.trans (by change (r x) ^ (Fintype.card B) = (r x) ^ p; rw [cardB])

private lemma pow_action {α T : Type*} [Monoid T] {π : Equiv.Perm α} {r : α → T} {p : ℕ}
    (h : ∀ x, r (π x) = r x ^ p) (k : ℕ) (x : α) : r ((π ^ k) x) = r x ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ' π, Equiv.Perm.mul_apply, h, ih, ← pow_mul, pow_succ]

private abbrev Pt :=
  Fin 6

private abbrev Edge :=
  Finset Pt

private abbrev Match :=
  Finset Edge

private abbrev Pent :=
  Finset Match

-- Each pentad partitions the fifteen pairs into five perfect matchings.
private def pats : Fin 6 → Pent :=
  ![{{{0, 1}, { 2, 4 }, { 3, 5 }}, {{0, 2}, { 1, 5 }, { 3, 4 }},
      {{0, 3}, { 1, 2 }, { 4, 5 }}, {{0, 4}, { 1, 3 }, { 2, 5 }},
      {{0, 5}, { 1, 4 }, { 2, 3 }}},
    {{{0, 1}, { 2, 3 }, { 4, 5 }}, {{0, 2}, { 1, 4 }, { 3, 5 }},
      {{0, 3}, { 1, 5 }, { 2, 4 }}, {{0, 4}, { 1, 3 }, { 2, 5 }},
      {{0, 5}, { 1, 2 }, { 3, 4 }}},
    {{{0, 1}, { 2, 3 }, { 4, 5 }}, {{0, 2}, { 1, 5 }, { 3, 4 }},
      {{0, 3}, { 1, 4 }, { 2, 5 }}, {{0, 4}, { 1, 2 }, { 3, 5 }},
      {{0, 5}, { 1, 3 }, { 2, 4 }}},
    {{{0, 1}, { 2, 4 }, { 3, 5 }}, {{0, 2}, { 1, 3 }, { 4, 5 }},
      {{0, 3}, { 1, 4 }, { 2, 5 }}, {{0, 4}, { 1, 5 }, { 2, 3 }},
      {{0, 5}, { 1, 2 }, { 3, 4 }}},
    {{{0, 1}, { 2, 5 }, { 3, 4 }}, {{0, 2}, { 1, 3 }, { 4, 5 }},
      {{0, 3}, { 1, 5 }, { 2, 4 }}, {{0, 4}, { 1, 2 }, { 3, 5 }},
      {{0, 5}, { 1, 4 }, { 2, 3 }}},
    {{{0, 1}, { 2, 5 }, { 3, 4 }}, {{0, 2}, { 1, 4 }, { 3, 5 }},
      {{0, 3}, { 1, 2 }, { 4, 5 }}, {{0, 4}, { 1, 5 }, { 2, 3 }},
      {{0, 5}, { 1, 3 }, { 2, 4 }}}]

private noncomputable abbrev ZF (R : Type*) [CommRing R] : Polynomial R :=
  X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 6 * X + 7

private noncomputable abbrev f : ℚ[X] :=
  ZF ℚ

private noncomputable abbrev L : Type :=
  f.SplittingField

private noncomputable abbrev Roots :=
  f.rootSet L

private def shift (g : Equiv.Perm Pt) : Equiv.Perm Pent :=
  Equiv.finsetCongr (Equiv.finsetCongr (Equiv.finsetCongr g))

private def value {R : Type*} [CommRing R] (w : Pt → R) (Q : Pent) :=
  ∑ s ∈ Q, (∑ e ∈ s, ∏ i ∈ e, w i) ^ 3

-- The product at 411 and its derivative are symmetric in the six roots.
private def res {R : Type*} [CommRing R] (w : Pt → R) :=
  ∏ j : Fin 6, ((411 : R) - value w (pats j))

private def der {R : Type*} [CommRing R] (w : Pt → R) :=
  ∑ i : Fin 6, ∏ j ∈ Finset.univ.erase i, ((411 : R) - value w (pats j))

private lemma mapValue {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (w : Pt → R)
    (Q : Pent) : g (value w Q) = value (g ∘ w) Q := by simp [value, map_sum, map_prod]

private lemma changeValue {R : Type*} [CommRing R] (g : Equiv.Perm Pt) (w : Pt → R)
    (Q : Pent) : value (w ∘ g) Q = value w (shift g Q) := by
  simp [value, shift, Equiv.finsetCongr_apply, Finset.sum_map, Finset.prod_map]

private def pointSet : Finset Pent :=
  Finset.univ.image pats

private lemma shifts (g h : Equiv.Perm Pt) (Q : Pent) :
    shift (g * h) Q = shift g (shift h Q) := by
  change ((h.trans g).finsetCongr.finsetCongr.finsetCongr) Q = _
  simp only [← Equiv.finsetCongr_trans, Equiv.trans_apply, shift]

private lemma permutes (g : Equiv.Perm Pt) :
    ∃ π : Equiv.Perm Pt, ∀ i, shift g (pats i) = pats (π i) := by
  have closed : ∀ (a b i : Pt), shift (Equiv.swap a b) (pats i) ∈ pointSet := by
    decide +kernel
  have pi (i : Pt) : ∃ j, shift g (pats i) = pats j := by
    induction g using Equiv.Perm.swap_induction_on generalizing i with
    | one =>
      exact
        ⟨i, by
          change ((Equiv.refl Pt).finsetCongr.finsetCongr.finsetCongr) _ = _
          simp only [Equiv.finsetCongr_refl]; rfl⟩
    | swap_mul h a b _ ih =>
      obtain ⟨j, hj⟩ := ih i; rw [shifts, hj]
      simpa [pointSet, eq_comm] using closed a b j
  classical
  choose q h using pi; have inject : Function.Injective pats := by decide +kernel
  have inj : Function.Injective q := fun i j e =>
    inject ((shift g).injective ((h i).trans ((congrArg pats e).trans (h j).symm)))
  exact ⟨Equiv.ofBijective q ((Finite.injective_iff_bijective).mp inj), h⟩

private lemma symRes {R : Type*} [CommRing R] (w : Pt → R) (g : Equiv.Perm Pt) :
    res (w ∘ g) = res w ∧ der (w ∘ g) = der w := by
  classical
  obtain ⟨π, h⟩ := permutes g
  have val (i) : value (w ∘ g) (pats i) = value w (pats (π i)) :=
    (changeValue ..).trans (congrArg _ (h i))
  dsimp only [res, der]; simp_rw [val]
  refine ⟨Equiv.prod_comp π (fun j => 411 - value w (pats j)), ?_⟩
  apply Fintype.sum_equiv π; intro i; apply Finset.prod_bij (fun j _ => π j)
  · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact π.injective.ne hj
  · intro _ _ _ _ h; exact π.injective h
  · intro j hj; refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun e => hj ((π.apply_symm_apply j).symm.trans (congrArg π e))
  · intros; rfl

private lemma bothMap {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (w : Pt → R) :
    g (res w) = res (g ∘ w) ∧ g (der w) = der (g ∘ w) := by
  constructor <;> simp only [res, der, map_prod, map_sum, map_sub, map_ofNat, mapValue]

private lemma isIntValue {R : Type*} [Field R] (w : Pt → R) (hw : ∀ i, IsIntegral ℤ (w i))
    (Q : Pent) : IsIntegral ℤ (value w Q) :=
  IsIntegral.sum _ fun _ _ =>
    (IsIntegral.sum _ fun _ _ => IsIntegral.prod _ fun i _ => hw i).pow _

private lemma desc {R : Type*} [Field R] [Algebra ℚ R] [FiniteDimensional ℚ R]
    [IsGalois ℚ R] (x : R) (int : IsIntegral ℤ x) (fix : ∀ g : Gal(R/ℚ), g x = x) :
    ∃ a : ℤ, (a : R) = x := by
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).mpr fix
  have ri : IsIntegral ℤ r :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ R).restrictScalars ℤ)
          (algebraMap ℚ R).injective).mp
      (hr ▸ int)
  obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := ℤ)).mp ri
  exact ⟨a, by rw [← hr, ← ha]; simp⟩

private lemma zMon (R : Type*) [CommRing R] [Nontrivial R] : (ZF R).Monic := by
  dsimp [ZF]; monicity!

private lemma zDegree (R : Type*) [CommRing R] [Nontrivial R] : (ZF R).natDegree = 6 := by
  dsimp [ZF]; compute_degree!

private lemma zMap {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) :
    (ZF R).map g = ZF T := by simp [ZF]

private abbrev hor {R : Type*} [CommRing R] (x : R) :=
  (((((x + 2) * x + 3) * x + 4) * x + 5) * x + 6) * x + 7

private lemma hEval {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (x : T) :
    aeval x (ZF R) = hor x := by simp [ZF, hor, map_ofNat]; ring

private lemma zSep : f.Separable := by
  refine
    ⟨C (1 / 7 : ℚ) * X ^ 0 + C (-3 / 28 : ℚ) * X ^ 1,
      C (-1 / 56 : ℚ) * X ^ 1 + C (1 / 56 : ℚ) * X ^ 2, ?_⟩
  apply Polynomial.funext; intro x; simp [f, ZF]; ring

private noncomputable def label : Pt ≃ Roots :=
  (Fintype.equivFinOfCardEq
      (by rw [card_rootSet_eq_natDegree zSep (SplittingField.splits _), zDegree])).symm

private noncomputable def w (i : Pt) : L :=
  (label i).val

local instance triangularSplitFact : Fact ((f.map (algebraMap ℚ L)).Splits) :=
  ⟨SplittingField.splits _⟩

private noncomputable def gact (g : Gal(L/ℚ)) : Equiv.Perm Pt :=
  (label.trans (Gal.galActionHom f L (Gal.restrict f L g))).trans label.symm

private lemma eqAct (g : Gal(L/ℚ)) (i : Pt) : w (gact g i) = g (w i) := by
  change (label (label.symm _) : L) = _; rw [label.apply_symm_apply]
  exact Gal.galActionHom_restrict f L g (label i)

private lemma wi (i : Pt) : IsIntegral ℤ (w i) :=
  ⟨ZF ℤ, zMon _, by
    change aeval (w i) (ZF ℤ) = 0; rw [hEval]
    have h : aeval (w i) f = 0 := (mem_rootSet.mp (label i).property).2; rw [hEval] at h
    exact h⟩

private lemma iw : ∃ a b : ℤ, (a : L) = res w ∧ (b : L) = der w := by
  have galois : IsGalois ℚ L := IsGalois.of_separable_splitting_field zSep
  have fix (g : Gal(L/ℚ)) : g (res w) = res w ∧ g (der w) = der w := by
    have eq : (fun j => g (w j)) = (fun j => w (gact g j)) :=
      _root_.funext fun j => (eqAct g j).symm
    have za : g (res w) = res ((fun x => g x) ∘ w) :=
      (bothMap g.toRingEquiv.toRingHom w).1
    have zb : g (der w) = der ((fun x => g x) ∘ w) :=
      (bothMap g.toRingEquiv.toRingHom w).2
    have aa := congrArg (@res L _) eq; have bb := congrArg (@der L _) eq
    exact
      ⟨za.trans (aa.trans (symRes w (gact g)).1),
        zb.trans (bb.trans (symRes w (gact g)).2)⟩
  have int (j : Pt) : IsIntegral ℤ ((411 : L) - value w (pats j)) :=
    (isIntegral_natCast (R := ℤ) 411).sub (isIntValue w wi _)
  obtain ⟨a, h⟩ :=
    desc (res w) (IsIntegral.prod _ fun j _ => int j : IsIntegral ℤ (res w))
      (fun g => (fix g).1)
  obtain ⟨b, k⟩ :=
    desc (der w)
      (IsIntegral.sum _ fun _ _ => IsIntegral.prod _ fun j _ => int j :
        IsIntegral ℤ (der w))
      (fun g => (fix g).2)
  exact ⟨a, b, h, k⟩

private lemma boundRoot (x : ℂ) (hx : hor x = 0) : ‖x‖ ≤ 8 := by
  by_contra! h; have id : x ^ 8 = 8 * x - 7 := by linear_combination (x - 1) ^ 2 * hx
  have b := norm_sub_le (8 * x) (7 : ℂ); rw [← id, norm_pow, norm_mul] at b
  norm_num at b; have t : 8 ^ 7 < ‖x‖ ^ 7 := pow_lt_pow_left₀ h (by norm_num) (by decide)
  nlinarith [mul_pos (sub_pos.mpr t) (show 0 < ‖x‖ by linarith)]

private abbrev B : ℕ :=
  411 + 5 * (3 * 8 ^ 2) ^ 3

private lemma bounds (a b : ℤ) (ha : (a : L) = res w) (hb : (b : L) = der w) :
    a.natAbs ≤ B ^ 6 ∧ (b - 38236520448).natAbs ≤ 6 * B ^ 5 + 38236520448 := by
  let g : L →ₐ[ℚ] ℂ := IsAlgClosed.lift; let v := g ∘ w
  have nv (i) : ‖v i‖ ≤ 8 := by
    apply boundRoot; have t := (mem_rootSet.mp (label i).2).2
    change aeval (w i) f = 0 at t; rw [hEval] at t
    simpa [v, hor, map_ofNat] using congrArg g t
  have shape :
    ∀ i : Pt, (pats i).card = 5 ∧ ∀ s ∈ pats i, s.card = 3 ∧ ∀ e ∈ s, e.card = 2 := by
    intro i
    have z :
      ∀ i : Pt,
        (pats i).card = 5 ∧
          ((pats i).filter
              (fun s => s.card ≠ 3 ∨ (s.filter (fun e => e.card ≠ 2)).card ≠ 0)) =
            ∅ :=
      by decide +kernel
    obtain ⟨a, c⟩ := z i; refine ⟨a, fun s hs => ?_⟩
    have h :
      s ∉
        (pats i).filter
          (fun s => s.card ≠ 3 ∨ (s.filter (fun e => e.card ≠ 2)).card ≠ 0) :=
      by rw [c]; simp
    simp only [Finset.mem_filter, hs, true_and, not_or, not_not, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at h
    simpa only [not_not] using h
  have bd (j : Pt) : ‖(411 : ℂ) - value v (pats j)‖ ≤ B := by
    have eq := shape j
    have sum :
      ∑ s ∈ pats j, ‖(∑ e ∈ s, ∏ i ∈ e, v i) ^ 3‖ ≤ ∑ _ ∈ pats j, ((3 * 8 ^ 2 : ℝ) ^ 3) := by
      apply Finset.sum_le_sum; intro s hs; rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _); apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _ ∈ s, (8 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro e he
          rw [norm_prod]
          simpa [(eq.2 s hs).2 e he] using
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg (v i)) (fun i _ => nv i) (s := e)
        _ = _ := by simp [(eq.2 s hs).1]
    have bound := (norm_sum_le (pats j) (fun s => (∑ e ∈ s, ∏ i ∈ e, v i) ^ 3)).trans sum
    have t := norm_sub_le (411 : ℂ) (value v (pats j))
    change ‖value v (pats j)‖ ≤ _ at bound
    simp only [Finset.sum_const, eq.1, nsmul_eq_mul, Nat.cast_ofNat] at bound
    norm_num at t; change _ ≤ (35389851 : ℝ); linarith
  have map := bothMap g.toRingHom w
  change g (res w) = res v ∧ g (der w) = der v at map
  have h1 : ‖(a : ℂ)‖ ≤ (B : ℝ) ^ 6 := by
    have z := congrArg g ha
    simp only [map_intCast] at z; rw [z, map.1]; unfold res; rw [norm_prod]
    simpa [v] using
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => bd i) (s := Finset.univ)
  have h2 : ‖(b : ℂ)‖ ≤ 6 * (B : ℝ) ^ 5 := by
    have z := congrArg g hb
    simp only [map_intCast] at z; rw [z, map.2]; unfold der; apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : Pt, (B : ℝ) ^ 5 := by
        apply Finset.sum_le_sum; intro i _; rw [norm_prod]
        simpa [v] using
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => bd a) (s :=
            Finset.univ.erase i)
      _ = _ := by simp [Pt]
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast] at h1 h2
  exact
    ⟨by exact_mod_cast h1,
      (Int.natAbs_sub_le b 38236520448).trans
        (Nat.add_le_add_right (by exact_mod_cast h2) _)⟩

private noncomputable abbrev ow (i : Pt) : NumberField.RingOfIntegers L :=
  ⟨w i, wi i⟩

private lemma splitIntegral :
    ZF (NumberField.RingOfIntegers L) = ∏ i : Pt, (X - C (ow i)) := by
  classical
  apply
    Polynomial.map_injective (algebraMap (NumberField.RingOfIntegers L) L)
      (FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers L) L)
  simp only [zMap, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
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
            change (ZF L).eval (w i) = 0; rw [← zMap (algebraMap ℚ L), eval_map]
            exact (mem_rootSet.mp (label i).2).2))
  exact
    eq_of_monic_of_dvd_of_natDegree_le
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) (zMon _) dv
      (by rw [zDegree, natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]; simp [Pt])

private lemma modular (p : ℕ) [Fact p.Prime] (v : Pt → ZMod p)
    (inj : Function.Injective v) (root : ∀ i, hor (v i) = 0) (a b : ℤ)
    (ha : (a : L) = res w) (hb : (b : L) = der w) :
    (a : ZMod p) = res v ∧ (b : ZMod p) = der v := by
  classical
  let number : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; have pm := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers L)
      P
  let := mQ; let := lies; let := Ideal.Quotient.field Q
  let T := NumberField.RingOfIntegers L ⧸ Q; let m := Ideal.Quotient.mk Q
  let ρ : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have fsplit := congrArg (Polynomial.map m) splitIntegral
  simp only [zMap, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at fsplit
  have all (i : Pt) : ∃ j, m (ow j) = ρ (v i) := by
    have h : (ZF T).eval (ρ (v i)) = 0 := by
      rw [← coe_aeval_eq_eval, hEval]
      simpa [hor, map_ofNat] using congrArg ρ (root i)
    rw [fsplit, eval_prod] at h
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, sub_eq_zero] at h
    exact h.imp fun j e => e.symm
  choose s hs using all
  have si : Function.Injective s := fun i j h =>
    inj (ρ.injective ((hs i).symm.trans ((congrArg (fun j => m (ow j)) h).trans (hs j))))
  let σ := Equiv.ofBijective s ((Finite.injective_iff_bijective).mp si)
  have e : (fun i => m (ow (σ i))) = ρ ∘ v := _root_.funext hs
  let ι := algebraMap (NumberField.RingOfIntegers L) L; have common := bothMap ι ow
  have ma := bothMap m ow; have mv := bothMap ρ v; have sy := symRes (m ∘ ow) σ
  have aa : (a : NumberField.RingOfIntegers L) = res ow :=
    Subtype.ext (ha.trans common.1.symm)
  have bb : (b : NumberField.RingOfIntegers L) = der ow :=
    Subtype.ext (hb.trans common.2.symm)
  have e' : (m ∘ ow) ∘ σ = ρ ∘ v := e; rw [e'] at sy
  constructor
  · apply ρ.injective; rw [map_intCast, mv.1, sy.1, ← ma.1, ← aa, map_intCast]
  · apply ρ.injective; rw [map_intCast, mv.2, sy.2, ← ma.2, ← bb, map_intCast]

-- At each of these split primes we list all six distinct roots.
private def primes : Fin 12 → ℕ :=
  ![1013, 3797, 6449, 6793, 7309, 9473, 11617, 11789, 12697, 13757, 14149, 14633]

private def witnesses : Fin 12 → Pt → ℕ :=
  ![![140, 292, 482, 604, 605, 914], ![669, 815, 1154, 2697, 2825, 3229],
    ![832, 1610, 1877, 4032, 4699, 6295], ![1411, 1846, 1868, 3869, 4630, 6753],
    ![366, 968, 3749, 5115, 5500, 6227], ![1447, 1635, 1740, 2776, 4678, 6668],
    ![1124, 2323, 4540, 6578, 9752, 10532], ![1691, 3115, 3147, 3587, 5120, 6916],
    ![482, 3205, 3384, 4096, 5758, 8467], ![3420, 8764, 9576, 9778, 10583, 12905],
    ![1622, 1643, 3180, 3546, 6625, 11680], ![154, 3408, 4361, 6150, 7445, 7746]]

private def vv (i : Fin 12) (j : Pt) : ZMod (primes i) :=
  (witnesses i j : ℕ)

set_option maxRecDepth 8192 in
private lemma cert : res w = 0 ∧ der w = 38236520448 := by
  have prime : ∀ i : Fin 12, (primes i).Prime := by
    intro i
    fin_cases i <;> norm_num [primes, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have tt :
    ∀ i : Fin 12,
      Function.Injective (vv i) ∧
        (∀ j, hor (vv i j) = 0) ∧ res (vv i) = 0 ∧ der (vv i) = 38236520448 :=
    by intro i; fin_cases i <;> decide +kernel
  obtain ⟨a, b, ha, hb⟩ := iw; have bs := bounds a b ha hb
  have check (i) : (primes i : ℤ) ∣ a ∧ (primes i : ℤ) ∣ (b - 38236520448) := by
    have pf : Fact (primes i).Prime := ⟨prime i⟩; obtain ⟨inj, root, v1, v2⟩ := tt i
    obtain ⟨c, d⟩ := modular (primes i) (vv i) inj root a b ha hb
    refine
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (c.trans v1),
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
    push_cast; rw [d, v2, sub_self]
  let M := ∏ i : Fin 12, primes i
  have zero (x : ℤ) (h : ∀ i, (primes i : ℤ) ∣ x) (lt : x.natAbs < M) : x = 0 := by
    have pair : ∀ i j : Fin 12, i ≠ j → (primes i).Coprime (primes j) := by decide +kernel
    have dz : (∏ i : Fin 12, (primes i : ℤ)) ∣ x :=
      Finset.prod_dvd_of_coprime
        (fun i _ j _ ij => Nat.isCoprime_iff_coprime.mpr (pair i j ij)) (fun i _ => h i)
    have dv : M ∣ x.natAbs := by
      rw [← Nat.cast_prod] at dz
      simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using dz
    by_contra ne; exact lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dv)
  have az :=
    zero a (fun i => (check i).1) (bs.1.trans_lt (by decide +kernel : B ^ 6 < M))
  have bz :=
    zero (b - 38236520448) (fun i => (check i).2)
      (bs.2.trans_lt (by decide +kernel : 6 * B ^ 5 + 38236520448 < M))
  rw [az, Int.cast_zero] at ha; rw [sub_eq_zero.mp bz] at hb
  exact ⟨ha.symm, by simpa using hb.symm⟩

private lemma singled : ∃! j : Pt, value w (pats j) = 411 := by
  classical
  have ⟨zr, nd⟩ := cert; obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp zr
  refine ⟨j, (sub_eq_zero.mp hj).symm, ?_⟩; intro k hk; by_contra ne
  have z : der w = 0 :=
    Finset.sum_eq_zero fun i _ =>
      by
      apply Finset.prod_eq_zero_iff.mpr; by_cases h : i = j
      · exact
          ⟨k, Finset.mem_erase.mpr ⟨h ▸ ne, Finset.mem_univ _⟩, sub_eq_zero.mpr hk.symm⟩
      · exact ⟨j, Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩, hj⟩
  rw [z] at nd; norm_num at nd

private lemma stable : ∃ j : Pt, ∀ g : Gal(L/ℚ), shift (gact g) (pats j) = pats j := by
  obtain ⟨j, hj, unique⟩ := singled; refine ⟨j, fun g => ?_⟩
  obtain ⟨π, h⟩ := permutes (gact g)
  have av := mapValue g.toRingEquiv.toRingHom w (pats j)
  change g (value w (pats j)) = value (fun i => g (w i)) _ at av
  have e : (fun i => g (w i)) = w ∘ gact g := _root_.funext fun i => (eqAct g i).symm
  rw [hj, map_ofNat, e, changeValue, h j] at av; rw [h j, unique (π j) av.symm]

-- Repeated squaring modulo the sextic gives Frobenius periods without identifying its roots.
private lemma powTable3 {T : Type*} [Field T] [CharP T 3] (x : T) (hx : hor x = 0) :
    x ^ (3 ^ 6) = x ∧
      x ^ (3 ^ 2) = 2 * x + 2 * x ^ 2 ∧ x ^ (3 ^ 3) = 1 + 2 * x ^ 2 + 2 * x ^ 5 := by
  have hp : (3 : T) = 0 := CharP.cast_eq_zero T 3
  have e2 : x ^ 2 = x ^ 2 := rfl
  have e4 : x ^ 4 = x ^ 4 := rfl
  have e9 : x ^ 9 = 2 * x + 2 * x ^ 2 :=
    calc
      _ = (x ^ 4 : T) ^ 2 * x := by ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (x + x ^ 2 + x ^ 3) * hx +
            (-3 * x - 5 * x ^ 2 - 6 * x ^ 3 - 5 * x ^ 4 - 4 * x ^ 5 - 3 * x ^ 6 -
                  2 * x ^ 7 -
                1 * x ^ 8) *
              hp
  have e3 : x ^ 3 = x ^ 3 := rfl
  have e6 : x ^ 6 = 2 + x ^ 2 + 2 * x ^ 3 + x ^ 5 :=
    calc
      _ = (x ^ 3 : T) ^ 2 := by ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (1) * hx + (-3 - 2 * x - 2 * x ^ 2 - 2 * x ^ 3 - 1 * x ^ 4 - 1 * x ^ 5) * hp
  have e13 : x ^ 13 = 1 + 2 * x ^ 2 + x ^ 3 + x ^ 5 :=
    calc
      _ = (2 + x ^ 2 + 2 * x ^ 3 + x ^ 5 : T) ^ 2 * x := by rw [← e6]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (2 + x + 2 * x ^ 3 + x ^ 4 + x ^ 5) * hx +
            (-5 - 5 * x - 6 * x ^ 2 - 8 * x ^ 3 - 7 * x ^ 4 - 10 * x ^ 5 - 5 * x ^ 6 -
                      4 * x ^ 7 -
                    3 * x ^ 8 -
                  1 * x ^ 9 -
                1 * x ^ 10) *
              hp
  have e27 : x ^ 27 = 1 + 2 * x ^ 2 + 2 * x ^ 5 :=
    calc
      _ = (1 + 2 * x ^ 2 + x ^ 3 + x ^ 5 : T) ^ 2 * x := by rw [← e13]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (2 + x + x ^ 4 + x ^ 5) * hx +
            (-5 - 6 * x - 6 * x ^ 2 - 3 * x ^ 3 - 5 * x ^ 4 - 6 * x ^ 5 - 3 * x ^ 6 -
                      3 * x ^ 7 -
                    1 * x ^ 8 -
                  1 * x ^ 9 -
                1 * x ^ 10) *
              hp
  have e5 : x ^ 5 = x ^ 5 := rfl
  have e11 : x ^ 11 = 2 * x ^ 3 + 2 * x ^ 4 :=
    calc
      _ = (x ^ 5 : T) ^ 2 * x := by ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (x ^ 3 + x ^ 4 + x ^ 5) * hx +
            (-3 * x ^ 3 - 5 * x ^ 4 - 6 * x ^ 5 - 5 * x ^ 6 - 4 * x ^ 7 - 3 * x ^ 8 -
                  2 * x ^ 9 -
                1 * x ^ 10) *
              hp
  have e22 : x ^ 22 = 2 + 2 * x ^ 3 + x ^ 4 :=
    calc
      _ = (2 * x ^ 3 + 2 * x ^ 4 : T) ^ 2 := by rw [← e11]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (1 + x ^ 2) * hx +
            (-3 - 2 * x - 4 * x ^ 2 - 4 * x ^ 3 - 3 * x ^ 4 - 2 * x ^ 5 + 2 * x ^ 7 +
                x ^ 8) *
              hp
  have e45 : x ^ 45 = 1 + x + x ^ 4 + 2 * x ^ 5 :=
    calc
      _ = (2 + 2 * x ^ 3 + x ^ 4 : T) ^ 2 * x := by rw [← e22]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (2 + 2 * x ^ 2 + x ^ 3) * hx +
            (-5 - 3 * x - 8 * x ^ 2 - 9 * x ^ 3 - 5 * x ^ 4 - 5 * x ^ 5 - 4 * x ^ 6 -
                1 * x ^ 7) *
              hp
  have e91 : x ^ 91 = 2 + 2 * x + x ^ 2 + 2 * x ^ 3 + x ^ 4 :=
    calc
      _ = (1 + x + x ^ 4 + 2 * x ^ 5 : T) ^ 2 * x := by rw [← e45]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (1 + 2 * x + 2 * x ^ 2 + 2 * x ^ 4 + x ^ 5) * hx +
            (-3 - 7 * x - 10 * x ^ 2 - 9 * x ^ 3 - 12 * x ^ 4 - 11 * x ^ 5 - 7 * x ^ 6 -
                      5 * x ^ 7 -
                    4 * x ^ 8 -
                  2 * x ^ 9 +
                x ^ 11) *
              hp
  have e182 : x ^ 182 = 2 :=
    calc
      _ = (2 + 2 * x + x ^ 2 + 2 * x ^ 3 + x ^ 4 : T) ^ 2 := by rw [← e91]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (2 + 2 * x + x ^ 2) * hx +
            (-4 - 6 * x - 7 * x ^ 2 - 4 * x ^ 3 - 2 * x ^ 4 - 2 * x ^ 5 - 1 * x ^ 6) * hp
  have e364 : x ^ 364 = 1 :=
    calc
      _ = (2 : T) ^ 2 := by rw [← e182]; ring
      _ = _ := by dsimp [hor] at hx; linear_combination (0) * hx + (1) * hp
  have e729 : x ^ 729 = x :=
    calc
      _ = (1 : T) ^ 2 * x := by rw [← e364]; ring
      _ = _ := by dsimp [hor] at hx; linear_combination (0) * hx + (0) * hp
  exact ⟨e729, e9, e27⟩

private lemma powTable13 {T : Type*} [Field T] [CharP T 13] (x : T) (hx : hor x = 0) :
    x ^ (13 ^ 5) = x ∧
      x ^ (13 ^ 1) = 9 + 4 * x + 12 * x ^ 2 + 7 * x ^ 3 + 2 * x ^ 4 + 3 * x ^ 5 := by
  have hp : (13 : T) = 0 := CharP.cast_eq_zero T 13
  have e3 : x ^ 3 = x ^ 3 := rfl
  have e6 : x ^ 6 = 6 + 7 * x + 8 * x ^ 2 + 9 * x ^ 3 + 10 * x ^ 4 + 11 * x ^ 5 :=
    calc
      _ = (x ^ 3 : T) ^ 2 := by ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (1) * hx + (-1 - 1 * x - 1 * x ^ 2 - 1 * x ^ 3 - 1 * x ^ 4 - 1 * x ^ 5) * hp
  have e13 : x ^ 13 = 9 + 4 * x + 12 * x ^ 2 + 7 * x ^ 3 + 2 * x ^ 4 + 3 * x ^ 5 :=
    calc
      _ = (6 + 7 * x + 8 * x ^ 2 + 9 * x ^ 3 + 10 * x ^ 4 + 11 * x ^ 5 : T) ^ 2 * x := by
        rw [← e6]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (8 + 7 * x + 6 * x ^ 2 + 5 * x ^ 3 + 4 * x ^ 4 + 4 * x ^ 5) * hx +
            (-5 - 5 * x - 4 * x ^ 2 + 6 * x ^ 4 + 13 * x ^ 5 + 24 * x ^ 6 + 25 * x ^ 7 +
                      24 * x ^ 8 +
                    21 * x ^ 9 +
                  16 * x ^ 10 +
                9 * x ^ 11) *
              hp
  have e2 : x ^ 2 = x ^ 2 := rfl
  have e5 : x ^ 5 = x ^ 5 := rfl
  have e11 : x ^ 11 = 6 * x ^ 3 + 8 * x ^ 4 :=
    calc
      _ = (x ^ 5 : T) ^ 2 * x := by ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (x ^ 3 + 11 * x ^ 4 + x ^ 5) * hx +
            (-1 * x ^ 3 - 7 * x ^ 4 - 6 * x ^ 5 - 5 * x ^ 6 - 4 * x ^ 7 - 3 * x ^ 8 -
                  2 * x ^ 9 -
                1 * x ^ 10) *
              hp
  have e22 : x ^ 22 = 7 + 9 * x + 9 * x ^ 2 + x ^ 3 + 6 * x ^ 4 + 11 * x ^ 5 :=
    calc
      _ = (6 * x ^ 3 + 8 * x ^ 4 : T) ^ 2 := by rw [← e11]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (12 + 7 * x + 12 * x ^ 2) * hx +
            (-7 - 10 * x - 15 * x ^ 2 - 12 * x ^ 3 - 10 * x ^ 4 - 8 * x ^ 5 - 2 * x ^ 6 +
                  5 * x ^ 7 +
                4 * x ^ 8) *
              hp
  have e45 : x ^ 45 = 10 + 8 * x + x ^ 2 + 9 * x ^ 3 + 8 * x ^ 4 + 8 * x ^ 5 :=
    calc
      _ = (7 + 9 * x + 9 * x ^ 2 + x ^ 3 + 6 * x ^ 4 + 11 * x ^ 5 : T) ^ 2 * x := by
        rw [← e22]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (6 + 10 * x + 5 * x ^ 2 + 6 * x ^ 3 + 7 * x ^ 4 + 4 * x ^ 5) * hx +
            (-4 - 5 * x + 4 * x ^ 3 + x ^ 5 + 12 * x ^ 6 + 17 * x ^ 7 + 12 * x ^ 8 +
                    2 * x ^ 9 +
                  9 * x ^ 10 +
                9 * x ^ 11) *
              hp
  have e90 : x ^ 90 = 11 + x + 6 * x ^ 2 + 2 * x ^ 3 + 2 * x ^ 4 + 3 * x ^ 5 :=
    calc
      _ = (10 + 8 * x + x ^ 2 + 9 * x ^ 3 + 8 * x ^ 4 + 8 * x ^ 5 : T) ^ 2 := by
        rw [← e45]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (9 + 2 * x + 3 * x ^ 2 + 12 * x ^ 4) * hx +
            (2 + 7 * x + 10 * x ^ 3 + 13 * x ^ 4 + 15 * x ^ 5 + 11 * x ^ 6 + 8 * x ^ 7 +
                    13 * x ^ 8 +
                  8 * x ^ 9 +
                4 * x ^ 10) *
              hp
  have e181 : x ^ 181 = 4 + 6 * x + 5 * x ^ 2 + 9 * x ^ 3 + 5 * x ^ 4 + 8 * x ^ 5 :=
    calc
      _ = (11 + x + 6 * x ^ 2 + 2 * x ^ 3 + 2 * x ^ 4 + 3 * x ^ 5 : T) ^ 2 * x := by
        rw [← e90]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (5 + x + 11 * x ^ 2 + x ^ 3 + 7 * x ^ 4 + 9 * x ^ 5) * hx +
            (-3 + 6 * x - 7 * x ^ 2 + 2 * x ^ 3 - 6 * x ^ 4 - 7 * x ^ 5 - 3 * x ^ 6 -
                      5 * x ^ 7 -
                    2 * x ^ 8 -
                  2 * x ^ 9 -
                1 * x ^ 10) *
              hp
  have e362 : x ^ 362 = 1 + 3 * x + 8 * x ^ 2 + 12 * x ^ 3 + x ^ 4 + 8 * x ^ 5 :=
    calc
      _ = (4 + 6 * x + 5 * x ^ 2 + 9 * x ^ 3 + 5 * x ^ 4 + 8 * x ^ 5 : T) ^ 2 := by
        rw [← e181]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (4 + 3 * x + 8 * x ^ 2 + 4 * x ^ 3 + 12 * x ^ 4) * hx +
            (-1 - 2 * x ^ 2 + x ^ 3 + 5 * x ^ 5 + 9 * x ^ 6 + 7 * x ^ 7 + 9 * x ^ 8 +
                  4 * x ^ 9 +
                4 * x ^ 10) *
              hp
  have e725 : x ^ 725 = 12 + 12 * x + 4 * x ^ 2 + 6 * x ^ 3 + 7 * x ^ 4 + 9 * x ^ 5 :=
    calc
      _ = (1 + 3 * x + 8 * x ^ 2 + 12 * x ^ 3 + x ^ 4 + 8 * x ^ 5 : T) ^ 2 * x := by
        rw [← e362]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (2 + 6 * x + 3 * x ^ 2 + 4 * x ^ 3 + 5 * x ^ 4 + 12 * x ^ 5) * hx +
            (-2 - 5 * x - 5 * x ^ 2 - 5 * x ^ 3 - 3 * x ^ 4 - 3 * x ^ 5 + 6 * x ^ 6 +
                        8 * x ^ 7 +
                      6 * x ^ 8 +
                    11 * x ^ 9 -
                  1 * x ^ 10 +
                4 * x ^ 11) *
              hp
  have e1450 : x ^ 1450 = 9 + 10 * x + 12 * x ^ 2 + 7 * x ^ 3 + 2 * x ^ 4 + 11 * x ^ 5 :=
    calc
      _ = (12 + 12 * x + 4 * x ^ 2 + 6 * x ^ 3 + 7 * x ^ 4 + 9 * x ^ 5 : T) ^ 2 := by
        rw [← e725]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (10 + 7 * x + 12 * x ^ 2 + 3 * x ^ 3 + 3 * x ^ 4) * hx +
            (5 + 13 * x + 4 * x ^ 2 + 5 * x ^ 3 + 13 * x ^ 4 + 23 * x ^ 5 + 17 * x ^ 6 +
                      8 * x ^ 7 +
                    10 * x ^ 8 +
                  9 * x ^ 9 +
                6 * x ^ 10) *
              hp
  have e2900 : x ^ 2900 = 12 + 5 * x + 2 * x ^ 2 + 6 * x ^ 3 + 5 * x ^ 4 + 12 * x ^ 5 :=
    calc
      _ = (9 + 10 * x + 12 * x ^ 2 + 7 * x ^ 3 + 2 * x ^ 4 + 11 * x ^ 5 : T) ^ 2 := by
        rw [← e1450]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (8 + 7 * x + 9 * x ^ 2 + 10 * x ^ 3 + 4 * x ^ 4) * hx +
            (1 + 6 * x + 13 * x ^ 2 + 13 * x ^ 3 + 10 * x ^ 4 + 19 * x ^ 5 + 16 * x ^ 6 +
                      17 * x ^ 7 +
                    9 * x ^ 8 +
                  2 * x ^ 9 +
                9 * x ^ 10) *
              hp
  have e5801 : x ^ 5801 = 6 + 2 * x + 7 * x ^ 2 + 2 * x ^ 3 + 10 * x ^ 4 :=
    calc
      _ = (12 + 5 * x + 2 * x ^ 2 + 6 * x ^ 3 + 5 * x ^ 4 + 12 * x ^ 5 : T) ^ 2 * x := by
        rw [← e2900]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (1 + 12 * x + 7 * x ^ 2 + 8 * x ^ 3 + x ^ 4 + x ^ 5) * hx +
            (-1 + 4 * x - 1 * x ^ 2 - 7 * x ^ 3 + x ^ 4 + 5 * x ^ 5 + 21 * x ^ 6 +
                        9 * x ^ 7 +
                      6 * x ^ 8 +
                    12 * x ^ 9 +
                  9 * x ^ 10 +
                11 * x ^ 11) *
              hp
  have e11602 : x ^ 11602 = 6 + 4 * x + 9 * x ^ 2 + 12 * x ^ 3 + 7 * x ^ 4 + 2 * x ^ 5 :=
    calc
      _ = (6 + 2 * x + 7 * x ^ 2 + 2 * x ^ 3 + 10 * x ^ 4 : T) ^ 2 := by
        rw [← e5801]
        ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (8 + 9 * x + 9 * x ^ 2) * hx +
            (-2 - 7 * x - 6 * x ^ 2 - 7 * x ^ 3 + 5 * x ^ 4 - 1 * x ^ 5 + 7 * x ^ 6 +
                  x ^ 7 +
                7 * x ^ 8) *
              hp
  have e23205 : x ^ 23205 = 10 + 6 * x + 6 * x ^ 2 + 7 * x ^ 3 + 10 * x ^ 4 + 7 * x ^ 5 :=
    calc
      _ = (6 + 4 * x + 9 * x ^ 2 + 12 * x ^ 3 + 7 * x ^ 4 + 2 * x ^ 5 : T) ^ 2 * x := by
        rw [← e11602]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (6 + x + 12 * x ^ 2 + 6 * x ^ 3 + 7 * x ^ 4 + 4 * x ^ 5) * hx +
            (-4 - 1 * x - 6 * x ^ 2 - 2 * x ^ 3 + 3 * x ^ 4 + 7 * x ^ 5 + 13 * x ^ 6 +
                      15 * x ^ 7 +
                    11 * x ^ 8 +
                  5 * x ^ 9 +
                x ^ 10) *
              hp
  have e46411 : x ^ 46411 = 8 + 6 * x + 3 * x ^ 2 + 4 * x ^ 3 + 2 * x ^ 5 :=
    calc
      _ = (10 + 6 * x + 6 * x ^ 2 + 7 * x ^ 3 + 10 * x ^ 4 + 7 * x ^ 5 : T) ^ 2 * x := by
        rw [← e23205]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (10 + 3 * x + 7 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4 + 10 * x ^ 5) * hx +
            (-6 + x + x ^ 3 + 6 * x ^ 4 + 11 * x ^ 5 + 16 * x ^ 6 + 12 * x ^ 7 +
                      12 * x ^ 8 +
                    12 * x ^ 9 +
                  9 * x ^ 10 +
                3 * x ^ 11) *
              hp
  have e92823 : x ^ 92823 = 6 + 3 * x + 4 * x ^ 3 + 5 * x ^ 4 + 11 * x ^ 5 :=
    calc
      _ = (8 + 6 * x + 3 * x ^ 2 + 4 * x ^ 3 + 2 * x ^ 5 : T) ^ 2 * x := by
        rw [← e46411]
        ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (1 + 6 * x + 6 * x ^ 2 + 7 * x ^ 3 + 5 * x ^ 4 + 4 * x ^ 5) * hx +
            (-1 + x + x ^ 2 - 3 * x ^ 3 - 3 * x ^ 4 - 7 * x ^ 5 - 4 * x ^ 6 - 3 * x ^ 7 -
                    3 * x ^ 8 -
                  1 * x ^ 9 -
                1 * x ^ 10) *
              hp
  have e185646 : x ^ 185646 = 11 + 8 * x + 2 * x ^ 3 + 9 * x ^ 4 + 12 * x ^ 5 :=
    calc
      _ = (6 + 3 * x + 4 * x ^ 3 + 5 * x ^ 4 + 11 * x ^ 5 : T) ^ 2 := by
        rw [← e92823]
        ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (11 + 2 * x + x ^ 2 + 11 * x ^ 3 + 4 * x ^ 4) * hx +
            (-4 - 4 * x - 5 * x ^ 2 - 7 * x ^ 3 - 5 * x ^ 4 + 3 * x ^ 5 - 1 * x ^ 7 +
                    6 * x ^ 8 +
                  7 * x ^ 9 +
                9 * x ^ 10) *
              hp
  have e371293 : x ^ 371293 = x :=
    calc
      _ = (11 + 8 * x + 2 * x ^ 3 + 9 * x ^ 4 + 12 * x ^ 5 : T) ^ 2 * x := by
        rw [← e185646]; ring
      _ = _ := by
        dsimp [hor] at hx
        linear_combination
          (6 * x + 7 * x ^ 2 + 10 * x ^ 3 + 6 * x ^ 4 + x ^ 5) * hx +
            (6 * x + 7 * x ^ 2 - 6 * x ^ 3 - 9 * x ^ 4 + 7 * x ^ 5 + 23 * x ^ 6 +
                        9 * x ^ 7 -
                      1 * x ^ 8 +
                    8 * x ^ 9 +
                  16 * x ^ 10 +
                11 * x ^ 11) *
              hp
  exact ⟨e371293, e13⟩

private lemma frobOrder (q n : ℕ) [Fact q.Prime] (good : (ZF (ZMod q)).Separable)
    (shape :
      ∀ (T : Type) [Field T] [CharP T q],
        (∀ x : T, hor x = 0 → x ^ (q ^ n) = x) ∧
          ∀ ℓ : ℕ,
            ℓ.Prime →
              ℓ ∣ n →
                ∃ P : T[X],
                  P ≠ 0 ∧
                    P.natDegree < 6 ∧
                      ∀ x : T, hor x = 0 → x ^ (q ^ (n / ℓ)) = x → P.eval x = 0) :
    ∃ g : f.Gal, orderOf (Gal.galActionHom f L g) = n := by
  let F := ZF ℤ; have m := zMon ℤ; have ratEq : rat F = f := zMap _
  have modEq : modp F q = ZF (ZMod q) := zMap _
  suffices H : ∃ σ : (rat F).Gal, orderOf (act F σ) = n
    by
    let test (P : ℚ[X]) :=
      letI splitFact : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) :=
        ⟨SplittingField.splits _⟩
      ∃ σ : P.Gal, orderOf (Gal.galActionHom P P.SplittingField σ) = n
    exact (congrArg test ratEq).mp H
  apply specialize m (ratEq ▸ zSep) q (modEq ▸ good)
  intro T fld ft alg _ σ r inj _ mem fr
  have charT : CharP T q :=
    charP_of_injective_algebraMap (algebraMap (ZMod q) T).injective q
  have root (i : Rts F) : hor (r i) = 0 := by
    have h := (mem_rootSet.mp (mem i)).2
    rw [modEq, hEval] at h; exact h
  obtain ⟨yes, no⟩ := shape T; refine ⟨σ, orderOf_eq_of_pow_and_pow_div_prime ?_ ?_⟩
  · apply Equiv.ext; intro i; apply inj; rw [pow_action fr]; exact yes (r i) (root i)
  · intro ℓ hp hd eq; obtain ⟨P, nz, small, bad⟩ := no ℓ hp hd
    let u (i : Rts F) : P.rootSet T :=
      ⟨r i,
        mem_rootSet.mpr
          ⟨nz, by
            rw [coe_aeval_eq_eval]; apply bad _ (root i); rw [← pow_action fr, eq]
            rfl⟩⟩
    have card :=
      Fintype.card_le_of_injective u (fun a b h => inj (congrArg Subtype.val h))
    rw [card_rootSet_eq_natDegree (ratEq ▸ zSep) (SplittingField.splits _), ←
      Nat.card_eq_fintype_card (α := P.rootSet T), ratEq, zDegree] at card
    have up : Nat.card (P.rootSet T) ≤ P.natDegree := P.ncard_rootSet_le T
    exact (card.trans up).not_gt small

private lemma zSepMod (q : ℕ) [Fact q.Prime] (h : (56 : ZMod q) ≠ 0) :
    (ZF (ZMod q)).Separable := by
  have bez : (8 - 6 * X) * ZF ℤ + (-X + X ^ 2) * (ZF ℤ).derivative = 56 := by
    apply Polynomial.funext; intro x; simp [ZF]; ring
  let φ := Int.castRingHom (ZMod q); have z := congrArg (Polynomial.map φ) bez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_neg, map_X, Polynomial.map_pow, Polynomial.map_ofNat,
    ← derivative_map] at z
  refine ⟨C (56 : ZMod q)⁻¹ * (8 - 6 * X), C (56 : ZMod q)⁻¹ * (-X + X ^ 2), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, z, ← C_ofNat, ← C_mul, inv_mul_cancel₀ h, C_1]

private lemma orders :
    (∃ g : f.Gal, orderOf (Gal.galActionHom f L g) = 6) ∧
      (∃ g : f.Gal, orderOf (Gal.galActionHom f L g) = 5) := by
  constructor
  · apply frobOrder 3 6 (zSepMod 3 (by decide)); intro T fld ch
    refine ⟨fun x h => (powTable3 x h).1, ?_⟩; intro ℓ hp hd
    have cases : ℓ = 2 ∨ ℓ = 3 := by
      have := Nat.le_of_dvd (by decide : 0 < 6) hd
      interval_cases ℓ <;> norm_num at *
    rcases cases with rfl | rfl
    · refine ⟨1 + 2 * X ^ 2 + 2 * X ^ 5 - X, ?_, ?_, ?_⟩
      · intro e; have h := congrArg (fun F : T[X] => F.eval 0) e; simp at h
      · compute_degree!
      · intro x hx h; have z := (powTable3 x hx).2.2; change x ^ (3 ^ 3) = x at h
        simp only [eval_sub, eval_add, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X,
          sub_eq_zero]
        exact z.symm.trans h
    · refine ⟨X + 2 * X ^ 2, ?_, ?_, ?_⟩
      · intro e; have h := congrArg (fun F : T[X] => F.coeff 1) e
        simp [coeff_ofNat_mul] at h
      · compute_degree!
      · intro x hx h; change x ^ (3 ^ 2) = x at h; have e := (powTable3 x hx).2.1; simp
        linear_combination e.symm.trans h
  · let triangularThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
    apply frobOrder 13 5 (zSepMod 13 (by decide +revert)); intro T fld ch
    refine ⟨fun x h => (powTable13 x h).1, ?_⟩; intro ℓ hp hd
    have z : ℓ = 5 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left hp.ne_one
    subst ℓ
    refine ⟨9 + 4 * X + 12 * X ^ 2 + 7 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 - X, ?_, ?_, ?_⟩
    · intro e
      have h : (9 : T) = 0 := by simpa using congrArg (fun F : T[X] => F.eval 0) e
      have k := CharP.cast_eq_zero_iff T 13 9; exact (by decide : ¬13 ∣ 9) (k.mp h)
    · compute_degree!
    · intro x hx h; change x ^ (13 ^ 1) = x at h; have e := (powTable13 x hx).2; simp
      linear_combination e.symm.trans h

private def Codes : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (n + 1) × Codes n

private def permOf : (n : ℕ) → Codes n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, (a, b) => Equiv.Perm.decomposeFin.symm (a, permOf n b)

private lemma codeSurj (n) : Function.Surjective (permOf n) := by
  induction n with
  | zero => exact fun _ => ⟨(), Subsingleton.elim ..⟩
  | succ n ih =>
    intro g
    obtain ⟨⟨u, v⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective g
    obtain ⟨b, rfl⟩ := ih v; exact ⟨(u, b), rfl⟩

private def px (i : Pt) : ZMod 5 :=
  if i = 5 then 1 else i.val

private def py (i : Pt) : ZMod 5 :=
  if i = 5 then 0 else 1

private def cross (i j : Pt) :=
  px i * py j - py i * px j

private def proj (a b c d : ZMod 5) (g : Equiv.Perm Pt) :=
  a * d - b * c ≠ 0 ∧
    ∀ i : Pt, (a * px i + b * py i) * py (g i) = (c * px i + d * py i) * px (g i)

private def testProjective (g : Equiv.Perm Pt) : Prop :=
  let u := g 5
  let v := g 0
  let x := g 1
  proj (cross x v * px u) (cross u x * px v) (cross x v * py u) (cross u x * py v) g

private lemma testUpper (g : Equiv.Perm Pt) (h : shift g (pats 0) = pats 0) :
    testProjective g := by
  obtain ⟨z, rfl⟩ := codeSurj 6 g
  have test :
    ∀ a : Fin 6,
      ∀ b : Fin 5,
        ∀ c : Fin 4,
          ∀ d : Fin 3,
            ∀ e : Fin 2,
              let v := permOf 6 (a, b, c, d, e, 0, ())
              shift v (pats 0) = pats 0 → testProjective v :=
    by dsimp only [testProjective, proj]; intro a; fin_cases a <;> decide +kernel
  rcases z with ⟨a, b, c, d, e, t, ⟨⟩⟩; have ht : t = (0 : Fin 1) := Fin.eq_zero t
  rw [ht] at h ⊢; exact test a b c d e h

-- Once the five-cycle is translation, these words recover dilation and inversion.
private def genWords : Fin 20 → List (Fin 2) × List (Fin 2) :=
  ![([0, 1, 1, 0, 1, 1, 1, 0], [0, 0, 1, 1]), ([0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0]),
    ([1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0]),
    ([0, 1, 0, 0, 1, 1, 0], [0, 0, 1, 1, 0, 1, 0, 1]),
    ([1, 0, 0, 0, 1, 1, 0], [1, 0, 1, 0]), ([1, 1, 0, 1, 1, 1, 0], [1, 1, 0, 0]),
    ([0, 0, 1, 0, 0, 0, 1, 1], [1, 1, 0, 1, 1]),
    ([1, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1, 0]), ([0, 0, 1, 0, 1, 1], [1, 1, 0, 0, 0]),
    ([1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 0]),
    ([0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0]), ([1, 0, 1, 1], [0, 1, 1, 0, 0]),
    ([0, 1, 0, 1, 1, 0], [1, 0, 0, 0, 1]), ([0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1]),
    ([1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 1, 1, 1]), ([0, 1, 0, 1, 1], [0, 0, 0, 1, 1]),
    ([1, 1, 0, 1, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 1]),
    ([0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 1, 1, 0, 0]), ([1, 0, 1, 1, 0], [0, 0, 1, 1, 0]),
    ([0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 1])]

-- Ordered by the images of infinity, zero and one, one word per projective map.
private def projectiveWords : Fin 120 → List (Fin 3) :=
  ![[1, 0, 2], [0, 2], [0, 0, 2, 1], [1, 1, 0, 2], [0, 2, 1], [0, 0, 1, 1, 2],
    [0, 0, 0, 2], [0, 1, 0, 2], [1, 0, 1, 2], [0, 0, 2], [0, 1, 2], [1, 1, 0, 1, 2],
    [0, 0, 1, 2], [0, 1, 1, 2], [0, 0, 0, 2, 1], [0, 0, 0, 0, 2], [2], [2, 1], [1, 2],
    [1, 1, 2], [2, 1, 0, 2], [2, 0, 2], [1, 2, 0, 2], [1, 1, 2, 0, 2], [0, 0, 2, 1, 0],
    [1, 0, 2, 0], [0, 2, 0], [1, 1, 0, 2, 0], [0, 0, 0, 2, 0], [0, 2, 1, 0], [0, 2, 0, 2],
    [0, 1, 0, 2, 0], [0, 1, 2, 0], [0, 0, 2, 0, 2], [0, 0, 2, 0], [0, 1, 2, 0, 2],
    [1, 1, 2, 0], [2, 0], [2, 1, 0], [1, 2, 0], [2, 0, 2, 1], [1, 2, 0, 2, 1],
    [0, 0, 2, 0, 0], [2, 0, 1, 0, 2], [1, 2, 0, 2, 0], [0, 2, 0, 2, 1], [2, 0, 2, 0],
    [0, 1, 0, 2, 0, 1], [0, 2, 0, 0], [0, 0, 2, 0, 1], [1, 0, 2, 0, 0],
    [0, 1, 2, 0, 2, 1], [0, 2, 0, 2, 0], [1, 0, 2, 0, 1], [0, 2, 0, 1],
    [0, 1, 0, 2, 0, 0], [1, 2, 0, 0], [2, 1, 0, 1], [2, 0, 0], [2, 0, 1], [2, 1, 0, 1, 2],
    [2, 0, 0, 2], [2, 0, 1, 2], [1, 2, 0, 0, 2], [0, 0, 2, 0, 0, 0], [2, 0, 2, 1, 0],
    [2, 0, 2, 0, 2], [1, 2, 0, 2, 0, 2], [2, 0, 2, 0, 0], [0, 0, 2, 0, 1, 2],
    [0, 2, 0, 2, 1, 0], [0, 2, 0, 0, 2], [1, 0, 2, 0, 0, 0], [0, 2, 0, 0, 0],
    [0, 2, 0, 1, 2], [0, 2, 0, 2, 0, 2], [2, 0, 1, 0], [1, 2, 0, 0, 0], [2, 0, 0, 1, 1],
    [2, 0, 0, 0], [2, 0, 0, 1, 2], [2, 0, 1, 1, 2], [0, 0, 2, 0, 0, 1],
    [1, 2, 0, 0, 1, 2], [0, 2, 0, 0, 1], [0, 0, 2, 0, 1, 1], [2, 0, 0, 2, 0],
    [0, 2, 0, 0, 1, 2], [1, 2, 0, 2, 0, 1], [0, 2, 0, 1, 1, 2], [2, 0, 2, 0, 1],
    [0, 1, 0, 2, 0, 1, 1], [0, 2, 0, 2, 0, 1], [0, 2, 0, 1, 1], [1, 0, 2, 0, 1, 1],
    [0, 2, 0, 0, 2, 0], [1, 2, 0, 0, 1], [2, 0, 0, 1], [2, 1, 0, 1, 1], [2, 0, 1, 1], [],
    [1], [1, 1, 1], [1, 1], [1, 1, 0], [0], [1, 0], [1, 1, 1, 0], [1, 1, 0, 1], [1, 0, 1],
    [0, 0], [0, 1], [0, 1, 0], [0, 1, 1, 1], [0, 0, 1, 1], [0, 0, 0], [0, 0, 0, 0],
    [0, 0, 1], [1, 0, 1, 1], [0, 1, 1]]

private def transP : Equiv.Perm Pt :=
  ⟨![1, 2, 3, 4, 0, 5], ![4, 0, 1, 2, 3, 5], by decide +kernel, by decide +kernel⟩

private def dilP : Equiv.Perm Pt :=
  ⟨![0, 2, 4, 1, 3, 5], ![0, 3, 1, 4, 2, 5], by decide +kernel, by decide +kernel⟩

private def invP : Equiv.Perm Pt :=
  ⟨![5, 1, 3, 2, 4, 0], ![5, 1, 3, 2, 4, 0], by decide +kernel, by decide +kernel⟩

private def seqPerm {n : ℕ} (s : Fin n → Equiv.Perm Pt) : List (Fin n) → Equiv.Perm Pt
  | [] => 1
  | i :: l => seqPerm s l * s i

private lemma seqMem {n : ℕ} (s : Fin n → Equiv.Perm Pt) (H : Subgroup (Equiv.Perm Pt))
    (h : ∀ i, s i ∈ H) (l : List (Fin n)) : seqPerm s l ∈ H := by
  induction l with
  | nil => exact H.one_mem
  | cons i l ih => exact H.mul_mem ih (h i)

private def pp (i : Fin 120) :=
  seqPerm ![transP, dilP, invP] (projectiveWords i)

private def tripleIdx (u v w : Pt) : Fin 120 :=
  Fin.ofNat 120
    (u.val * 20 + (v.val - (if u < v then 1 else 0)) * 4 +
      (w.val - (if u < w then 1 else 0) - (if v < w then 1 else 0)))

private def idPerm (g : Equiv.Perm Pt) :=
  tripleIdx (g 5) (g 0) (g 1)

private def actionPoint (a b c d : ZMod 5) (i : Pt) : Pt :=
  let t := c * px i + d * py i
  if t = 0 then 5 else Fin.ofNat 6 (((a * px i + b * py i) * t ^ 3).val)

private lemma covered (g : Equiv.Perm Pt) {a b c d : ZMod 5} (hm : proj a b c d g) :
    g = pp (idPerm g) := by
  have single :
    ∀ a b c d : ZMod 5,
      a * d - b * c ≠ 0 →
        ∀ i j : Pt,
          (a * px i + b * py i) * py j = (c * px i + d * py i) * px j →
            j = actionPoint a b c d i :=
    by intro a; fin_cases a <;> decide +kernel
  have covers :
    ∀ a b c d : ZMod 5,
      a * d - b * c ≠ 0 →
        let t := actionPoint a b c d
        ∀ i : Pt, t i = pp (tripleIdx (t 5) (t 0) (t 1)) i :=
    by intro a; fin_cases a <;> decide +kernel
  have eq (i : Pt) := single _ _ _ _ hm.1 i (g i) (hm.2 i); apply Equiv.ext; intro i
  dsimp only [idPerm]; rw [eq i, eq 5, eq 0, eq 1]; exact covers _ _ _ _ hm.1 i

private lemma enumInv (i : Fin 120) : idPerm (pp i) = i := by
  have all : ∀ j : Fin 120, idPerm (pp j) = j := by decide +kernel
  exact all i

private lemma twoGenerators (H : Subgroup (Equiv.Perm Pt)) (yH : transP ∈ H)
    (x : Equiv.Perm Pt) (xH : x ∈ H) (ord : orderOf x = 6)
    (stab : shift x (pats 0) = pats 0) : ∀ i : Fin 120, pp i ∈ H := by
  let good (v : Equiv.Perm Pt) := v ^ 6 = 1 ∧ v ^ 3 ≠ 1 ∧ v ^ 2 ≠ 1
  let ok (v : Equiv.Perm Pt) :=
    ∃ j : Fin 20,
      seqPerm ![transP, v] (genWords j).1 = dilP ∧
        seqPerm ![transP, v] (genWords j).2 = invP
  have tab :
    ∀ a : Fin 6,
      ∀ b : Fin 5,
        ∀ c : Fin 4,
          ∀ d : Fin 3,
            ∀ e : Fin 2,
              let v := permOf 6 (a, b, c, d, e, 0, ())
              shift v (pats 0) = pats 0 → good v → ok v :=
    by dsimp only [good, ok]; intro a; fin_cases a <;> decide +kernel
  have gx : good x := by
    refine ⟨ord ▸ pow_orderOf_eq_one x, ?_, ?_⟩ <;> intro h <;>
          have u := orderOf_dvd_of_pow_eq_one h <;>
        rw [ord] at u <;>
      norm_num at u
  have found : ok x := by
    obtain ⟨⟨a, b, c, d, e, t, ⟨⟩⟩, rfl⟩ := codeSurj 6 x
    have ht : t = (0 : Fin 1) := Fin.eq_zero t; rw [ht] at stab gx ⊢
    exact tab _ _ _ _ _ stab gx
  obtain ⟨j, jd, ji⟩ := found
  have words (l) : seqPerm ![transP, x] l ∈ H :=
    seqMem _ H (by intro i; fin_cases i <;> first | exact yH | exact xH) l
  have dh := words (genWords j).1; have ih := words (genWords j).2; rw [jd] at dh
  rw [ji] at ih
  exact fun i => seqMem _ H (by
    intro t; fin_cases t <;> first | exact yH | exact dh | exact ih) _

private noncomputable abbrev images (e : Pt ≃ Roots) : f.Gal →* Equiv.Perm Pt :=
  (e.symm.permCongrHom.toMonoidHom).comp ((Gal.galActionHom f L).comp (Gal.restrict f L))

private lemma actual (e : Pt ≃ Roots) (s : f.Gal) (i : Pt) :
    ((e (images e s i)) : L) = s (e i) := by
  change ((e (e.symm _)) : L) = _
  rw [e.apply_symm_apply]; exact Gal.galActionHom_restrict f L s (e i)

private lemma faithful (e : Pt ≃ Roots) : Function.Injective (images e) :=
  e.symm.permCongrHom.injective.comp
    ((Gal.galActionHom_injective f L).comp
      (Finite.injective_iff_surjective.mpr (Gal.restrict_surjective f L)))

private lemma transportOrder (e : Pt ≃ Roots) {n : ℕ}
    (h : ∃ g : f.Gal, orderOf (Gal.galActionHom f L g) = n) :
    ∃ s : f.Gal, orderOf (images e s) = n := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨s, hs⟩ := Gal.restrict_surjective f L g; refine ⟨s, ?_⟩
  change orderOf (e.symm.permCongrHom (Gal.galActionHom f L (Gal.restrict f L s))) = _
  rw [hs, e.symm.permCongrHom.orderOf_eq, hg]

private lemma normalizeFive (y : Equiv.Perm Pt) (hy : orderOf y = 5) :
    ∃ k : Equiv.Perm Pt, k * y * k⁻¹ = transP := by
  have tr : orderOf transP = 5 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro ℓ h d
    have e := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp d).resolve_left h.ne_one
    subst ℓ; decide +kernel
  have cyc {g : Equiv.Perm Pt} (hg : orderOf g = 5) : g.cycleType = { 5 } := by
    have h :=
      Equiv.Perm.isCycle_of_prime_order' (show (orderOf g).Prime by rw [hg]; decide)
        (show Fintype.card Pt < 2 * orderOf g by rw [hg]; decide)
    rw [h.cycleType, ← h.orderOf, hg]
  exact
    isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr ((cyc hy).trans (cyc tr).symm))

private lemma normalizedRange :
    ∃ e : Pt ≃ Roots,
      (∀ v : Equiv.Perm Pt, v ∈ (images e).range ↔ ∃ a b c d : ZMod 5, proj a b c d v) ∧
        Nat.card f.Gal = 120 := by
  classical
  obtain ⟨y, hy⟩ := transportOrder label orders.2
  obtain ⟨k, hk⟩ := normalizeFive (images label y) hy
  let e := k.symm.trans label; let A := images e; let H := A.range
  have ch (s : f.Gal) : A s = k * (gact s) * k⁻¹ := by apply Equiv.ext; intro i; rfl
  have yt : A y = transP := (ch y).trans hk
  obtain ⟨j, js⟩ := stable; obtain ⟨π, hπ⟩ := permutes k
  have hs (s : f.Gal) : shift (A s) (pats (π j)) = pats (π j) :=
    calc
      _ = shift (A s * k) (pats j) := by rw [shifts, hπ]
      _ = shift (k * gact s) (pats j) := by rw [ch]; simp [mul_assoc]
      _ = _ := by rw [shifts, js s, hπ]
  have only : ∀ i : Pt, shift transP (pats i) = pats i → i = 0 := by decide +kernel
  have hp := hs y; rw [yt] at hp; have jj := only _ hp
  have stab (v : Equiv.Perm Pt) (hv : v ∈ H) : shift v (pats 0) = pats 0 := by
    obtain ⟨s, rfl⟩ := hv; simpa only [jj] using hs s
  have top {v : Equiv.Perm Pt} (hv : v ∈ H) : ∃ a b c d : ZMod 5, proj a b c d v :=
    ⟨_, _, _, _, testUpper v (stab v hv)⟩
  obtain ⟨x, hx⟩ := transportOrder e orders.1; have xH : A x ∈ H := ⟨x, rfl⟩
  have gen := twoGenerators H ⟨y, yt⟩ (A x) xH hx (stab _ xH)
  let u (i : Fin 120) : H := ⟨pp i, gen i⟩
  have ub : Function.Bijective u := by
    constructor
    · intro i j h
      exact
        (enumInv i).symm.trans
          ((congrArg (fun v : H => idPerm v.val) h).trans (enumInv j))
    · intro v; obtain ⟨a, b, c, d, m⟩ := top v.prop
      exact ⟨idPerm v.val, Subtype.ext (covered _ m).symm⟩
  have ca := Nat.card_congr (Equiv.ofBijective u ub)
  have cb :=
    Nat.card_congr
      (Equiv.ofBijective A.rangeRestrict
        ⟨fun i j h => faithful e (congrArg Subtype.val h), A.rangeRestrict_surjective⟩)
  refine ⟨e, fun v => ⟨top, ?_⟩, by simpa using cb.trans ca.symm⟩; rintro ⟨a, b, c, d, h⟩
  rw [covered v h]; apply gen

/-- **The Galois group of $X^6+2X^5+3X^4+4X^3+5X^2+6X+7$ is $\mathrm{PGL}_2(\mathbb F_5)$.**
The six roots can be labelled by the points of $\mathbb P^1(\mathbb F_5)$ so that the permutations
induced by rational Galois automorphisms are precisely the fractional linear transformations. In
particular the Galois group has order 120.

Source: posed as an exercise in J. S. Milne,
[*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08,
Exercise 8-3, p. 152, with Milne’s solution on p. 158.
-/
public theorem triangular_coefficient_sextic_projective_galois_action :
    let F : ℚ[X] := X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 6 * X + 7
    let E := F.SplittingField
    let U (i : Fin 6) : ZMod 5 := if i = 5 then 1 else i.val
    let V (i : Fin 6) : ZMod 5 := if i = 5 then 0 else 1
    Nat.card F.Gal = 120 ∧
      ∃ e : Fin 6 ≃ F.rootSet E,
        ∀ v : Equiv.Perm (Fin 6),
          (∃ σ : F.Gal, ∀ i, σ (e i).val = (e (v i)).val) ↔
            ∃ a b c d : ZMod 5,
              a * d - b * c ≠ 0 ∧
                ∀ i, (a * U i + b * V i) * V (v i) = (c * U i + d * V i) * U (v i) := by
  obtain ⟨e, h, c⟩ := normalizedRange; refine ⟨c, e, fun v => ?_⟩
  change _ ↔ ∃ a b c d : ZMod 5, proj a b c d v; rw [← h]; constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, Equiv.ext fun i => e.injective (Subtype.ext ((actual e s i).trans (hs i)))⟩
  · rintro ⟨s, rfl⟩; exact ⟨s, fun i => (actual e s i).symm⟩


end Polynomial
