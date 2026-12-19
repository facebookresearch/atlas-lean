/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DedekindDomain.FactorizationEquiv
public import MathlibExt.RingTheory.FractionalIdeal.GroupAction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic

/-!
# Ramification residues of invariant fractional ideals

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 4, Exercise 4-2.
-/

namespace NumberField
open IsDedekindDomain FractionalIdeal Ideal UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors FractionalIdealUnits Pointwise
private abbrev Pl (F : Type*) [Field F] [NumberField F] :=
  HeightOneSpectrum (𝓞 F)

private abbrev Id (F : Type*) [Field F] [NumberField F] :=
  (FractionalIdeal (𝓞 F)⁰ F)ˣ

private noncomputable abbrev vals {F : Type*} [Field F] [NumberField F] (I : Id F) :
    Pl F →₀ ℤ :=
  unitsToFinsupp F I

private noncomputable abbrev singleI {F : Type*} [Field F] [NumberField F] (p : Pl F) :
    Id F :=
  Units.mk0 _ (coeIdeal_ne_zero.mpr p.ne_bot)

private lemma vind {F : Type*} [Field F] [NumberField F] (P : Id F → Prop) (one : P 1)
    (mul : ∀ x y, P x → P y → P (x * y)) (s : ∀ (p : Pl F) (n : ℤ), P ((singleI p) ^ n))
    (I : Id F) : P I := by
  let e := factorizationMulEquiv (R := 𝓞 F) F
  have h (f : Pl F →₀ ℤ) : P (e.symm (Multiplicative.ofAdd f)) := by
    induction f using Finsupp.induction_linear with
    | zero => simpa using one
    | add x y hx hy => rw [ofAdd_add, map_mul]; exact mul _ _ hx hy
    | single p n =>
      convert s p n using 1; apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]; exact symm_single_zpow F p n
  exact e.symm_apply_apply I ▸ h (Multiplicative.toAdd (e I))

private lemma vmul {F : Type*} [Field F] [NumberField F] (I J : Id F) (p : Pl F) :
    vals (I * J) p = vals I p + vals J p :=
  congrArg (fun f : Pl F →₀ ℤ => f p) (unitsToFinsupp_mul F I J)

private lemma vpow {F : Type*} [Field F] [NumberField F] (p : Pl F) (I : Id F) (n : ℤ) :
    vals (I ^ n) p = n * vals I p := by
  change count F p _ = _
  rw [Units.val_zpow_eq_zpow_val, count_zpow]; rfl

open Classical in
private lemma vsingle {F : Type*} [Field F] [NumberField F] (p q : Pl F) :
    vals (singleI p) q = if p = q then 1 else 0 :=
  count_maximal F q p

variable (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private def below (q : Pl L) : Pl F :=
  ⟨q.asIdeal.under (𝓞 F), inferInstance, fun e =>
    q.ne_bot (Ideal.eq_bot_of_under_eq_bot e)⟩

private lemma belowSur : Function.Surjective (below F L) := by
  intro p
  obtain ⟨Q, hQ, hp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p.asIdeal
  have eq := hp.over
  have nz : Q ≠ ⊥ := by intro e; rw [e, Ideal.under_bot] at eq; exact p.ne_bot eq
  exact ⟨⟨Q, hQ.isPrime, nz⟩, HeightOneSpectrum.ext eq.symm⟩

private lemma finiteFiber (p : Pl F) : ((below F L) ⁻¹' { p }).Finite := by
  let J := p.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))
  have non : J ≠ 0 := Ideal.map_ne_bot_of_ne_bot p.ne_bot
  apply (Ideal.finite_factors non).subset; intro q h; change below F L q = p at h
  apply Ideal.dvd_iff_le.mpr; apply Ideal.map_le_iff_le_comap.mpr
  exact (congrArg HeightOneSpectrum.asIdeal h).symm.le

private noncomputable abbrev extendI : Id F →* Id L :=
  Units.map (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom

private noncomputable abbrev idx (p : Pl F) :=
  p.asIdeal.ramificationIdxIn (𝓞 L)

variable [IsGalois F L]

private noncomputable instance invariantIdealRingGalois :
    IsGaloisGroup Gal(L/F) (𝓞 F) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing _ _ _ F L

private lemma idxAt (q : Pl L) :
    idx F L (below F L q) = q.asIdeal.ramificationIdx (𝓞 F) := by
  let _invariantIdealLiesOver : q.asIdeal.LiesOver (below F L q).asIdeal := ⟨rfl⟩
  exact Ideal.ramificationIdxIn_eq_ramificationIdx _ _ Gal(L/F)

private lemma iPos (p : Pl F) : 0 < idx F L p :=
  Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (B := 𝓞 L) Gal(L/F))

open Classical in
private lemma primeMap (p : Pl F) (q : Pl L) :
    vals (extendI F L (singleI p)) q = if p = below F L q then (idx F L p : ℤ) else 0 := by
  classical
  let J := p.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))
  have j0 : J ≠ 0 := Ideal.map_ne_bot_of_ne_bot p.ne_bot
  change
    count L q
        ((FractionalIdeal.extendedHom L (𝓞 L)) (p.asIdeal : FractionalIdeal (𝓞 F)⁰ F)) =
      _
  rw [FractionalIdeal.extendedHom_coeIdeal_eq_map, count_coeIdeal L q j0]
  have ct :
    (Associates.mk q.asIdeal).count (Associates.mk J).factors =
      (normalizedFactors J).count q.asIdeal := by
    rw [Associates.factors_mk _ j0,
      Associates.count_some (Associates.irreducible_mk.mpr q.irreducible), ←
      Multiset.count_map_eq_count' _ _ Subtype.val_injective,
      Associates.map_subtype_coe_factors', factors_eq_normalizedFactors, ←
      Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 L)))]
  split_ifs with eq
  · let _invariantPrimeAbove : q.asIdeal.LiesOver p.asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal eq⟩
    rw [ct, ←
      Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p.asIdeal
        q.asIdeal j0,
      eq, idxAt]
  · have non : ¬q.asIdeal ∣ J := by
      intro dv; apply eq; apply HeightOneSpectrum.ext
      apply p.isMaximal.eq_of_le (below F L q).isPrime.ne_top
      exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp dv)
    have z := mt (Associates.count_ne_zero_iff_dvd j0 q.irreducible).mp non
    push Not at z; exact_mod_cast z

private lemma mapV (I : Id F) (q : Pl L) :
    vals (extendI F L I) q = idx F L (below F L q) * vals I (below F L q) := by
  classical
  apply
    vind (fun J => vals (extendI F L J) q = idx F L (below F L q) * vals J (below F L q))
      _ _ _ I
  · simp [vals]
  · intro x y hx hy; rw [map_mul, vmul, vmul, hx, hy, mul_add]
  · intro p n; rw [map_zpow, vpow, vpow, primeMap, vsingle]
    by_cases eq : p = below F L q <;> simp [eq, mul_comm]

private def moved (g : Gal(L/F)) (p : Pl L) : Pl L :=
  ⟨g • p.asIdeal, inferInstance, by
    intro e
    have h := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) e; exact p.ne_bot (by simpa using h)⟩

omit [NumberField F] [IsGalois F L] in
private lemma movedInj (g : Gal(L/F)) : Function.Injective (moved F L g) := by
  intro x y h; apply HeightOneSpectrum.ext
  apply (MulAction.injective g : Function.Injective (fun I : Ideal (𝓞 L) => g • I))
  exact congrArg HeightOneSpectrum.asIdeal h

omit [NumberField F] [IsGalois F L] in
private lemma vmoved (g : Gal(L/F)) (q : Pl L) (I : Id L) :
    vals (g • I) (moved F L g q) = vals I q := by
  classical
  apply vind (fun J => vals (g • J) (moved F L g q) = vals J q) _ _ _ I
  · simp [vals]
  · intro x y hx hy; rw [smul_mul', vmul, vmul, hx, hy]
  · intro p n
    have es : g • singleI p = singleI (moved F L g p) := by
      apply Units.ext
      change g • (p.asIdeal : FractionalIdeal (𝓞 L)⁰ L) = _
      exact FractionalIdeal.smul_coeIdeal g _
    rw [smul_zpow', es, vpow, vpow, vsingle, vsingle]; simp only [(movedInj F L g).eq_iff]

private def fixed : Subgroup (Id L)
    where
  carrier := {I | ∀ g : Gal(L/F), g • I = I}
  one_mem' := fun _ => smul_one _
  mul_mem' := fun hx hy g => by rw [smul_mul', hx g, hy g]
  inv_mem' := fun hx g => by rw [smul_inv', hx g]

private lemma invariant (I : Id L) :
    I ∈ fixed F L ↔ ∀ p q, below F L p = below F L q → vals I p = vals I q := by
  constructor
  · intro hi p q e
    let _invariantPrimeLiesLeft : p.asIdeal.LiesOver (below F L p).asIdeal := ⟨rfl⟩
    let _invariantPrimeLiesRight : q.asIdeal.LiesOver (below F L p).asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal e⟩
    obtain ⟨g, hg⟩ :=
      Ideal.exists_smul_eq_of_isGaloisGroup (below F L p).asIdeal p.asIdeal q.asIdeal
        Gal(L/F)
    have m : moved F L g p = q := HeightOneSpectrum.ext hg
    have z := vmoved F L g p I; rw [hi g, m] at z; exact z.symm
  · intro H g; apply (factorizationMulEquiv L).injective
    apply Multiplicative.toAdd.injective; ext q; change vals (g • I) q = vals I q
    let v := moved F L g⁻¹ q
    have h : moved F L g v = q := by
      apply HeightOneSpectrum.ext
      change g • (g⁻¹ • q.asIdeal) = _; simp
    rw [← h, vmoved]; apply H; apply HeightOneSpectrum.ext
    exact (Ideal.under_smul (𝓞 F) v.asIdeal g).symm

private noncomputable def primeLift :=
  Function.surjInv (belowSur F L)

omit [IsGalois F L] in
private lemma liftDown (p : Pl F) : below F L (primeLift F L p) = p :=
  Function.surjInv_eq (belowSur F L) p

private noncomputable def pull (a : Pl F →₀ ℤ) : Pl L →₀ ℤ :=
  Finsupp.ofSupportFinite (fun q => a (below F L q))
    (by
      apply a.hasFiniteSupport.preimage' (f := below F L)
      exact fun p _ => finiteFiber F L p)

private noncomputable def Viso : fixed F L ≃* Multiplicative (Pl F →₀ ℤ) := by
  classical
  let down (J : fixed F L) :=
    Finsupp.onFinset ((vals J.val).support.image (below F L))
      (fun p => vals J.val (primeLift F L p))
      (by
        intro p h
        exact Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr h, liftDown F L p⟩)
  let up (a : Pl F →₀ ℤ) : fixed F L :=
    ⟨(factorizationMulEquiv L).symm (.ofAdd (pull F L a)),
      (invariant F L _).mpr
        (by
          intro p q eq
          change
            ((factorizationMulEquiv L) ((factorizationMulEquiv L).symm _)).toAdd p =
              ((factorizationMulEquiv L) ((factorizationMulEquiv L).symm _)).toAdd q
          rw [MulEquiv.apply_symm_apply]; change a (below F L p) = a (below F L q)
          rw [eq])⟩
  refine
    { toFun := fun J => .ofAdd (down J), invFun := fun a => up a.toAdd, left_inv := ?_,
      right_inv := ?_, map_mul' := ?_ }
  · intro J; apply Subtype.ext; apply (factorizationMulEquiv L).injective
    change
      (factorizationMulEquiv L)
          ((factorizationMulEquiv L).symm (.ofAdd (pull F L (down J)))) =
        _
    rw [MulEquiv.apply_symm_apply]; apply Multiplicative.toAdd.injective; ext q
    change vals J.val (primeLift F L (below F L q)) = vals J.val q
    exact (invariant F L J.val).mp J.property _ _ (liftDown F L _)
  · intro a; apply Multiplicative.toAdd.injective; ext p
    change
      ((factorizationMulEquiv L) ((factorizationMulEquiv L).symm _)).toAdd
          (primeLift F L p) =
        a.toAdd p
    rw [MulEquiv.apply_symm_apply]
    change a.toAdd (below F L (primeLift F L p)) = a.toAdd p; rw [liftDown]
  · intro x y; apply Multiplicative.toAdd.injective; ext p; exact vmul x.val y.val _

private lemma vIsoAt (J : fixed F L) (q : Pl L) :
    (Viso F L J).toAdd (below F L q) = vals J.val q :=
  (invariant F L J.val).mp J.property _ _ (liftDown F L _)

private noncomputable def inExt : Id F →* fixed F L :=
  (extendI F L).codRestrict _
    (fun J => (invariant F L _).mpr (fun p q eq => by rw [mapV, mapV, eq]))

private lemma finiteRam : {p : Pl F | idx F L p ≠ 1}.Finite := by
  let _invariantDifferentAlgebra := FractionRing.liftAlgebra (𝓞 F) (FractionRing (𝓞 L))
  have nz : differentIdeal (𝓞 F) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  apply ((Ideal.finite_factors nz).image (below F L)).subset
  intro p hp; let q := primeLift F L p; refine ⟨q, ?_, liftDown F L _⟩
  by_contra nd
  let _invariantUnramified : Algebra.IsUnramifiedAt (𝓞 F) q.asIdeal :=
    not_dvd_differentIdeal_iff.mp nd
  apply hp; rw [← liftDown F L p, idxAt]; exact q.asIdeal.ramificationIdx_eq_one _

private noncomputable abbrev ram :=
  (finiteRam F L).toFinset

private noncomputable def residue :
    fixed F L →* Multiplicative ((p : ↥(ram F L)) → ZMod (idx F L p.val))
    where
  toFun J := .ofAdd (fun p => ((Viso F L J).toAdd p.val : ZMod (idx F L p.val)))
  map_one' := by apply Multiplicative.toAdd.injective; ext; simp
  map_mul' x y := by apply Multiplicative.toAdd.injective; ext; simp

private lemma onto : Function.Surjective (residue F L) := by
  classical
  intro a
  let f : Pl F →₀ ℤ :=
    Finsupp.onFinset (ram F L)
      (fun p => if h : p ∈ ram F L then (a.toAdd ⟨p, h⟩).cast else 0)
      (by intro p h; by_contra hn; simp [hn] at h)
  refine ⟨(Viso F L).symm (.ofAdd f), ?_⟩; apply Multiplicative.toAdd.injective; funext p
  change
    (Int.cast (((Viso F L) ((Viso F L).symm (.ofAdd f))).toAdd p.val) :
        ZMod (idx F L p.val)) =
      a.toAdd p
  rw [MulEquiv.apply_symm_apply]
  change
    (Int.cast (if h : p.val ∈ ram F L then ((a.toAdd ⟨p.val, h⟩).cast : ℤ) else 0) :
        ZMod (idx F L p.val)) =
      a.toAdd p
  rw [dite_eq_left p.property, ZMod.intCast_zmod_cast]

private lemma kernel : (residue F L).ker = (inExt F L).range := by
  classical
  ext J; change residue F L J = 1 ↔ ∃ I, inExt F L I = J
  have re (p : ↥(ram F L)) :
    (residue F L J).toAdd p = ((Viso F L J).toAdd p.val : ZMod _) := rfl
  have extV (I : Id F) (p : Pl F) :
    (Viso F L (inExt F L I)).toAdd p = idx F L p * vals I p := by
    rw [← liftDown F L p, vIsoAt]; change vals (extendI F L I) _ = _; rw [mapV, liftDown]
  constructor
  · intro z; let b := (Viso F L J).toAdd
    have dv (p : Pl F) : (idx F L p : ℤ) ∣ b p := by
      by_cases h : p ∈ ram F L
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; rw [← re ⟨p, h⟩, z]; rfl
      · have eq : idx F L p = 1 := by simpa [ram] using h
        rw [eq]; simp
    let a :=
      Finsupp.onFinset b.support (fun p => b p / (idx F L p : ℤ))
        (by intro p h; apply Finsupp.mem_support_iff.mpr; intro eq; simp [eq] at h)
    let I : Id F := (factorizationMulEquiv F).symm (.ofAdd a)
    refine ⟨I, (Viso F L).injective ?_⟩; apply Multiplicative.toAdd.injective; ext p
    rw [extV]
    change
      (idx F L p : ℤ) *
          ((factorizationMulEquiv F) ((factorizationMulEquiv F).symm _)).toAdd p =
        b p
    rw [MulEquiv.apply_symm_apply]; exact Int.mul_ediv_cancel' (dv p)
  · rintro ⟨I, rfl⟩; apply Multiplicative.toAdd.injective; ext p; rw [re, extV]; simp

private noncomputable def quotIso :
    (fixed F L ⧸ (inExt F L).range) ≃*
      Multiplicative ((p : ↥(ram F L)) → ZMod (idx F L p.val)) :=
  (QuotientGroup.quotientMulEquivOfEq (kernel F L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onto F L))

private lemma quotientData :
    ∃ (s : Finset (Pl F)) (H : Subgroup (Id L)) (u : Id F →* H) (e :
      (H ⧸ u.range) ≃* Multiplicative ((p : ↥s) → ZMod (idx F L p.val))),
      (∀ p, p ∈ s ↔ idx F L p ≠ 1) ∧
        (∀ J, J ∈ H ↔ ∀ g : Gal(L/F), g • J = J) ∧
          (∀ I, (u I).val = extendI F L I) ∧
            (∀ (J : H) (p : ↥s) (q : Pl L),
                q.asIdeal.LiesOver p.val.asIdeal →
                  (e (QuotientGroup.mk J)).toAdd p =
                    (vals J.val q : ZMod (idx F L p.val))) ∧
              Nat.card (H ⧸ u.range) = ∏ p ∈ s, idx F L p := by
  classical
  refine
    ⟨ram F L, fixed F L, inExt F L, quotIso F L, fun p => Set.Finite.mem_toFinset _,
      fun _ => Iff.rfl, fun _ => rfl, ?_, ?_⟩
  · intro J p q h; change ((Viso F L J).toAdd p.val : ZMod (idx F L p.val)) = _
    have eq : p.val = below F L q := HeightOneSpectrum.ext h.over
    exact
      congrArg (fun z : ℤ => (z : ZMod (idx F L p.val)))
        ((congrArg (fun x => (Viso F L J).toAdd x) eq).trans (vIsoAt F L J q))
  · rw [Nat.card_congr (quotIso F L).toEquiv]
    change Nat.card ((p : ↥(ram F L)) → ZMod (idx F L p.val)) = _; rw [Nat.card_pi]
    simp only [Nat.card_zmod]; exact Finset.prod_attach _ _

private lemma cyclicStep (a b c : ℕ) (bp : 0 < b) (eq : a * b = c) :
    ∃ h : ZMod a →+ ZMod c,
      Function.Injective h ∧
        (∀ z : ℤ, h z = ((b : ℤ) * z : ℤ)) ∧ Nonempty ((ZMod c ⧸ h.range) ≃+ ZMod b) := by
  classical
  subst c
  let h : ZMod a →+ ZMod (a * b) :=
    ZMod.lift a
      ⟨zmultiplesHom (ZMod (a * b)) (b : ZMod (a * b)), by
        change (a : ℤ) • (b : ZMod (a * b)) = 0; rw [zsmul_eq_mul]; push_cast
        exact_mod_cast (ZMod.natCast_self (a * b))⟩
  have rule (z : ℤ) : h z = ((b : ℤ) * z : ℤ) := by
    rw [show h (z : ZMod a) = z • (b : ZMod (a * b)) from ZMod.lift_coe ..]
    simp [zsmul_eq_mul, mul_comm]
  let red := (ZMod.castHom (dvd_mul_left b a) (ZMod b)).toAddMonoidHom
  have ker : red.ker = h.range := by
    ext x; obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x; constructor
    · intro mem
      have e : (z : ZMod b) = 0 :=
        (map_intCast (ZMod.castHom (dvd_mul_left b a) (ZMod b)) z).symm.trans mem
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
      exact ⟨(t : ZMod a), by rw [rule, ← ht]⟩
    · rintro ⟨v, eq⟩; obtain ⟨t, rfl⟩ := ZMod.intCast_surjective v; rw [← eq, rule]
      change ZMod.castHom (dvd_mul_left b a) (ZMod b) _ = 0; rw [map_intCast]; simp
  refine
    ⟨h, ?_, rule,
      ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective red
            (ZMod.castHom_surjective (dvd_mul_left b a)))⟩⟩
  intro x y; obtain ⟨s, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
  rw [rule, rule, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast; rw [← mul_sub, mul_comm (a : ℤ)]
  exact (Int.mul_dvd_mul_iff_left (by exact_mod_cast bp.ne')).mp

private lemma towerData (M : Type*) [Field M] [NumberField M] [Algebra F M] [Algebra L M]
    [IsScalarTower F L M] [IsGalois F M] (J : Id L) (hJ : J ∈ fixed F L) :
    (extendI L M J ∈ fixed F M) ∧
      ∀ q : Pl M,
        let P := below L M q
        let p := below F M q
        let a := idx F L p
        let b := idx L M P
        let c := idx F M p
        a * b = c ∧
          ∃ h : ZMod a →+ ZMod c,
            Function.Injective h ∧
              (∀ z : ℤ, h z = ((b : ℤ) * z : ℤ)) ∧
                h (vals J P) = ((vals (extendI L M J) q : ℤ) : ZMod c) ∧
                  Nonempty ((ZMod c ⧸ h.range) ≃+ ZMod b) := by
  classical
  let _invariantUpperGalois : IsGalois L M := IsGalois.tower_top_of_isGalois F L M
  have tower (q : Pl M) : below F L (below L M q) = below F M q := by
    apply HeightOneSpectrum.ext; exact Ideal.under_under ..
  have mul (q : Pl M) :
    idx F L (below F M q) * idx L M (below L M q) = idx F M (below F M q) := by
    let _invariantIntermediatePrimeAbove :
      (below L M q).asIdeal.LiesOver (below F M q).asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal (tower q).symm⟩
    exact
      Ideal.ramificationIdxIn_mul_ramificationIdxIn (below L M q).asIdeal Gal(L/F) (𝓞 M)
        Gal(M/F) Gal(M/L)
  refine ⟨(invariant F M _).mpr ?_, ?_⟩
  · intro p q eq; rw [mapV, mapV]
    have hh : idx L M (below L M p) = idx L M (below L M q) := by
      apply Nat.eq_of_mul_eq_mul_left (iPos F L (below F M p)); rw [mul, eq, mul]
    have coord :=
      (invariant F L J).mp hJ (below L M p) (below L M q)
        ((tower p).trans (eq.trans (tower q).symm))
    rw [hh, coord]
  · intro q P p a b c; have fac : a * b = c := mul q
    obtain ⟨h, inj, mult, quot⟩ := cyclicStep a b c (iPos L M P) fac
    refine ⟨fac, h, inj, mult, ?_, quot⟩; rw [mult, mapV]

/-- **Invariant fractional ideals modulo extended ideals in a Galois tower.**
In a finite Galois extension of number fields, take the group of invariant nonzero
fractional ideals modulo the ideals extended from the base. Its coordinates are the common
prime exponents above each ramified finite prime, reduced modulo its ramification index.
All coordinate choices occur, and the group order is the product of those indices. In a
Galois tower, extension multiplies the coordinate by the next ramification index. The
coordinate map is injective and its cokernel is cyclic of that next order. No quotient by
principal ideals is taken here.

Source: posed as an exercise in J. S. Milne,
[*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08,
Exercise 4-2, p. 83, solution p. 155, with Proposition 4.1(b), p. 69. The exercise asks for
the tower law for the indices; the invariant-ideal quotient and its maps are derived here.
-/
public theorem galois_invariant_fractional_ideals_modulo_extension_in_towers :
    (∃ (s : Finset (HeightOneSpectrum (𝓞 F))) (H : Subgroup ((FractionalIdeal (𝓞 L)⁰ L)ˣ))
        (u : (FractionalIdeal (𝓞 F)⁰ F)ˣ →* H) (e :
        (H ⧸ u.range) ≃*
          Multiplicative ((p : ↥s) → ZMod (p.val.asIdeal.ramificationIdxIn (𝓞 L)))),
        (∀ p, p ∈ s ↔ p.asIdeal.ramificationIdxIn (𝓞 L) ≠ 1) ∧
          (∀ J, J ∈ H ↔ ∀ g : Gal(L/F), g • J = J) ∧
            (∀ I,
                (u I).val =
                  Units.map (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom I) ∧
              (∀ (J : H) (p : ↥s) (q : HeightOneSpectrum (𝓞 L)),
                  q.asIdeal.LiesOver p.val.asIdeal →
                    (e (QuotientGroup.mk J)).toAdd p =
                      (FractionalIdeal.count L q J.val.val :
                        ZMod (p.val.asIdeal.ramificationIdxIn (𝓞 L)))) ∧
                Nat.card (H ⧸ u.range) = ∏ p ∈ s, p.asIdeal.ramificationIdxIn (𝓞 L)) ∧
      ∀ (M : Type*) [Field M] [NumberField M] [Algebra F M] [Algebra L M]
        [IsScalarTower F L M] [IsGalois F M] (J : (FractionalIdeal (𝓞 L)⁰ L)ˣ),
        (∀ g : Gal(L/F), g • J = J) →
          let I := Units.map (FractionalIdeal.extendedHom M (𝓞 M)).toMonoidHom J
          (∀ g : Gal(M/F), g • I = I) ∧
            ∀ (q : HeightOneSpectrum (𝓞 M)) (P : HeightOneSpectrum (𝓞 L)),
              q.asIdeal.LiesOver P.asIdeal →
                let p := q.asIdeal.under (𝓞 F)
                let a := p.ramificationIdxIn (𝓞 L)
                let b := P.asIdeal.ramificationIdxIn (𝓞 M)
                let c := p.ramificationIdxIn (𝓞 M)
                a * b = c ∧
                  ∃ h : ZMod a →+ ZMod c,
                    Function.Injective h ∧
                      (∀ z : ℤ, h z = ((b : ℤ) * z : ℤ)) ∧
                        h (FractionalIdeal.count L P J.val) =
                            (FractionalIdeal.count M q I.val : ZMod c) ∧
                          Nonempty ((ZMod c ⧸ h.range) ≃+ ZMod b) := by
  refine ⟨quotientData F L, ?_⟩; intro M _ _ _ _ _ _ J fixedJ I
  have res := towerData F L M J fixedJ; refine ⟨res.1, ?_⟩; intro q P lies
  have eq : P = below L M q := HeightOneSpectrum.ext lies.over
  subst P; exact res.2 q


end NumberField
