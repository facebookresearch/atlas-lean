/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
# Comparing the augmentation lattice and the quotient by the diagonal
-/

namespace groupCohomology
open CategoryTheory Module Additive
variable {G : Type} [Group G] [Fintype G]
private abbrev V (G : Type) :=
  G → ℤ

private noncomputable def aug (G : Type) [Fintype G] : V G →ₗ[ℤ] ℤ :=
  ∑ i, LinearMap.proj i

omit [Group G] in
private lemma augVal (v : V G) : aug G v = ∑ i, v i := by simp [aug]

private noncomputable abbrev I (G : Type) [Fintype G] :=
  (aug G).ker

private abbrev J (G : Type) [Group G] :=
  (LinearMap.proj (R := ℤ) (φ := fun _ : G => ℤ) (1 : G)).ker

private noncomputable def normed (v : V G) : J G :=
  ⟨fun x => v x - v 1, sub_self _⟩

private noncomputable def pr (G : Type) [Group G] : V G →ₗ[ℤ] J G
    where
  toFun := normed
  map_add' v
    w :=
    Subtype.ext
      (funext
        (fun x => by
          change v x + w x - (v 1 + w 1) = _
          change _ = (v x - v 1) + (w x - w 1); ring))
  map_smul' a
    v :=
    Subtype.ext (funext (fun x => by change a * v x - a * v 1 = a * (v x - v 1); ring))

omit [Fintype G] in
private lemma prSur : Function.Surjective (pr G) := fun v =>
  ⟨v.val,
    Subtype.ext
      (funext
        (fun x => by
          change v.val x - v.val 1 = v.val x
          rw [show v.val 1 = 0 from v.property, sub_zero]))⟩

private noncomputable def move (g : G) (v : V G) : V G := fun x => v (x * g)

private lemma augMove (g : G) (v : V G) : aug G (move g v) = aug G v := by
  rw [augVal, augVal]; exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

private noncomputable def ir (H : Subgroup G) : Rep ℤ H :=
  Rep.of
    (show Representation ℤ H (I G) from
      {
        toFun := fun h =>
          { toFun := fun v => ⟨move h.val v.val, (augMove ..).trans v.property⟩,
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        map_one' := by ext v x; change v.val (x * 1) = v.val x; rw [mul_one],
        map_mul' := by
          intro h g; ext v x
          change v.val (x * (h.val * g.val)) = v.val ((x * h.val) * g.val)
          rw [mul_assoc] })

private noncomputable def jr (H : Subgroup G) : Rep ℤ H :=
  Rep.of
    (show Representation ℤ H (J G) from
      {
        toFun := fun h =>
          { toFun := fun v => normed (move h.val v.val),
            map_add' := fun a b => (pr G).map_add (move h.val a.val) (move h.val b.val),
            map_smul' := fun a v => (pr G).map_smul a (move h.val v.val) },
        map_one' := by
          ext v x; change v.val (x * 1) - v.val (1 * 1) = v.val x
          rw [mul_one, mul_one, show v.val 1 = 0 from v.property, sub_zero],
        map_mul' := by
          intro a b; ext v x
          change
            v.val (x * (a.val * b.val)) - v.val (1 * (a.val * b.val)) =
              v.val ((x * a.val) * b.val) - v.val (1 * b.val) -
                (v.val ((1 * a.val) * b.val) - v.val (1 * b.val))
          simp only [one_mul, mul_assoc]; ring })

private noncomputable def incl (H : Subgroup G) : ir H ⟶ jr H :=
  Rep.ofHom
    ⟨(pr G).comp (I G).subtype, fun g => by
      ext v x
      change
        v.val (x * g.val) - v.val (1 * g.val) =
          v.val (x * g.val) - v.val 1 - (v.val (1 * g.val) - v.val 1)
      ring⟩

private noncomputable def δv (H : Subgroup G) (v : V G) : cocycles₁ (ir H) :=
  ⟨fun g => ⟨move g.val v - v, by rw [LinearMap.mem_ker, map_sub, augMove, sub_self]⟩,
    (mem_cocycles₁_iff _).mpr
      (fun g h =>
        Subtype.ext
          (funext
            (fun x => by
              change
                v (x * (g.val * h.val)) - v x =
                  (v ((x * g.val) * h.val) - v (x * g.val)) + (v (x * g.val) - v x)
              rw [mul_assoc]; ring)))⟩

private lemma auxDelta (H : Subgroup G) (z : cocycles₁ (ir H)) : ∃ v : V G, δv H v = z := by
  classical
  let t (x : G) := (x : G ⧸ H).out
  have ht (x : G) : (t x : G ⧸ H) = (x : G ⧸ H) := Quotient.out_eq _
  let h (x : G) : H := ⟨(t x)⁻¹ * x, QuotientGroup.eq.mp (ht x)⟩
  let v (x : G) := (z (h x)).val (t x)
  refine ⟨v, cocycles₁_ext (fun g => Subtype.ext (funext (fun x => ?_)))⟩
  have q : (↑(x * g.val) : G ⧸ H) = (x : G ⧸ H) :=
    Eq.symm (QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using g.property))
  have tt : t (x * g.val) = t x := congrArg Quotient.out q
  have hh : h (x * g.val) = h x * g :=
    Subtype.ext
      (by
        change (t (x * g.val))⁻¹ * (x * g.val) = ((t x)⁻¹ * x) * g.val
        rw [tt, mul_assoc])
  have zc :=
    congrArg (fun w : ir H => w.val (t x)) ((mem_cocycles₁_iff z).mp z.property (h x) g)
  change v (x * g.val) - v x = (z g).val x; dsimp only [v]; rw [hh, tt]
  change
    (z (h x * g)).val (t x) = (z g).val (t x * (h x).val) + (z (h x)).val (t x) at zc
  rw [show t x * (h x).val = x by change t x * ((t x)⁻¹ * x) = x; group] at zc; omega

open Classical in
private noncomputable def pt (i : G) (a : ℤ) : V G := fun x => if x = i then a else 0

omit [Group G] in
private lemma sumPt (i : G) (a : ℤ) : aug G (pt i a) = a := by
  classical rw [augVal]; simp [pt]

private lemma fixedSums (H : Subgroup G) (v : V G) (fix : ∀ h : H, move h.val v = v) :
    (Nat.card H : ℤ) ∣ aug G v := by
  classical
  let _augSubFintype := Fintype.ofFinite H
  let _augQuotFintype := Fintype.ofFinite (G ⧸ H); let t (q : G ⧸ H) := q.out
  let E : ((G ⧸ H) × H) ≃ G :=
    { toFun := fun a => t a.1 * a.2.val,
      invFun := fun x =>
        ((x : G ⧸ H), ⟨(t (x : G ⧸ H))⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq _)⟩),
      left_inv := by
        rintro ⟨q, h⟩
        have eq : (↑(t q * h.val) : G ⧸ H) = q :=
          (QuotientGroup.eq.mpr
                (show (t q * h.val)⁻¹ * t q ∈ H by rw [mul_inv_rev]; simp)).trans
            (Quotient.out_eq q)
        apply Prod.ext eq; apply Subtype.ext; change (t _)⁻¹ * _ = _
        rw [eq, inv_mul_cancel_left],
      right_inv := fun x => mul_inv_cancel_left _ _ }
  refine ⟨∑ q, v (t q), ?_⟩; rw [augVal, ← E.sum_comp]
  change (∑ a : (G ⧸ H) × H, v (t a.1 * a.2.val)) = _
  rw [Fintype.sum_prod_type, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
  have eq (h : H) : v (t q * h.val) = v (t q) := congrFun (fix h) (t q)
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card]

private noncomputable def classI (H : Subgroup G) : V G →+ H1 (ir H)
    where
  toFun v := H1π _ (δv H v)
  map_zero' := by
    rw [show δv H (0 : V G) = 0 from
        cocycles₁_ext (fun h => Subtype.ext (funext (fun x => sub_zero (0 : ℤ)))),
      map_zero]
  map_add' v
    w := by
    rw [← map_add]; apply congrArg (H1π (ir H)); apply cocycles₁_ext; intro h
    apply Subtype.ext; funext x
    change
      v (x * h.val) + w (x * h.val) - (v x + w x) =
        (v (x * h.val) - v x) + (w (x * h.val) - w x)
    ring

private lemma classKer (H : Subgroup G) (v : V G) :
    classI H v = 0 ↔ (Nat.card H : ℤ) ∣ aug G v := by
  classical
  change H1π (ir H) (δv H v) = 0 ↔ _; rw [H1π_eq_zero_iff]; constructor
  · rintro ⟨b, hb⟩
    have fix (h : H) : move h.val (v - b.val) = v - b.val := by
      funext x
      have eq := congrArg (fun f : H → ir H => (f h).val x) hb
      change b.val (x * h.val) - b.val x = v (x * h.val) - v x at eq
      change v (x * h.val) - b.val (x * h.val) = v x - b.val x; omega
    have z := fixedSums H _ fix
    rwa [map_sub, show aug G b.val = 0 from b.property, sub_zero] at z
  · rintro ⟨a, ha⟩; let u : V G := fun x => if x ∈ H then a else 0
    have su : aug G u = (Nat.card H : ℤ) * a := by
      rw [augVal]; dsimp only [u]
      rw [← Finset.sum_filter]; let f := Finset.univ.filter (fun x : G => x ∈ H)
      have e : f ≃ H := Equiv.subtypeEquivRight (fun x => by simp [f])
      rw [Finset.sum_const, nsmul_eq_mul]; congr 2
      exact
        (Fintype.card_coe f).symm.trans
          ((Fintype.card_eq_nat_card).trans (Nat.card_congr e))
    let b : I G := ⟨v - u, by change aug G (v - u) = 0; rw [map_sub, su, ha, sub_self]⟩
    refine ⟨b, ?_⟩; funext h; apply Subtype.ext; funext x
    change (v (x * h.val) - u (x * h.val)) - (v x - u x) = v (x * h.val) - v x
    have e : u (x * h.val) = u x := by
      dsimp [u]
      simp only [H.mul_mem_cancel_right h.property]
    rw [e]; ring

private noncomputable def integralDelta (H : Subgroup G) : ℤ →+ H1 (ir H) :=
  (classI H).comp (zmultiplesHom _ (pt (1 : G) 1))

private lemma deltaVal (H : Subgroup G) (a : ℤ) : integralDelta H a = classI H (pt 1 a) := by
  classical
  apply congrArg (classI H); funext x
  change a • (if x = 1 then (1 : ℤ) else 0) = _; by_cases h : x = 1 <;> simp [pt, h]

private lemma classEq (H : Subgroup G) (x y : V G) :
    classI H x = classI H y ↔
      (aug G x : ZMod (Nat.card H)) = (aug G y : ZMod (Nat.card H)) := by
  rw [← sub_eq_zero, ← map_sub, classKer, map_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact dvd_sub_comm

private lemma modelI (H : Subgroup G) :
    ∃ E : ZMod (Nat.card H) ≃+ H1 (ir H), ∀ v : V G, E (aug G v) = classI H v := by
  classical
  let h := Nat.card H; let f := integralDelta H
  have zero : f h = 0 := by
    rw [show f h = classI H (pt 1 (h : ℤ)) from deltaVal H _, classKer, sumPt]
  let e := ZMod.lift h ⟨f, zero⟩
  have lift (a : ℤ) : e (a : ZMod h) = classI H (pt 1 a) :=
    (ZMod.lift_castAddHom h ⟨f, zero⟩ a).trans (deltaVal _ _)
  have val (v : V G) : e (aug G v) = classI H v :=
    (lift _).trans ((classEq H _ _).mpr (by rw [sumPt]))
  have bi : Function.Bijective e := by
    constructor
    · intro x y eq; obtain ⟨a, rfl⟩ := (ZMod.intCast_surjective (n := h)) x
      obtain ⟨b, rfl⟩ := (ZMod.intCast_surjective (n := h)) y
      rw [lift, lift, classEq, sumPt, sumPt] at eq; exact eq
    · intro z
      induction z using H1_induction_on with
      | h c => obtain ⟨v, rfl⟩ := auxDelta H c; exact ⟨_, val v⟩
  exact ⟨AddEquiv.ofBijective e bi, val⟩

private noncomputable def degMap : J G →ₗ[ℤ] ZMod (Nat.card G) :=
  (Int.castAddHom _).toIntLinearMap.comp ((aug G).comp (J G).subtype)

private lemma degPr (v : V G) : degMap (normed v) = (aug G v : ZMod (Nat.card G)) := by
  change ((aug G (fun x => v x - v 1) : ℤ) : ZMod (Nat.card G)) = _
  rw [augVal, augVal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_eq_nat_card]
  push_cast; rw [ZMod.natCast_self, zero_mul, sub_zero]

private noncomputable def mapD (H : Subgroup G) :
    jr H ⟶ Rep.trivial ℤ H (ZMod (Nat.card G)) :=
  Rep.ofHom
    ⟨degMap, fun h => by
      ext v; change degMap (normed (move h.val v.val)) = degMap v
      rw [degPr, augMove]; rfl⟩

private lemma exactLI (H : Subgroup G) :
    Function.Injective (incl H).hom ∧
      Function.Exact (incl H).hom (mapD H).hom ∧ Function.Surjective (mapD H).hom := by
  classical
  have eq (v : I G) : (incl H).hom v = normed v.val := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have h' (x : G) : a.val x - b.val x = a.val 1 - b.val 1 := by
      have e := congrArg (fun v : jr H => v.val x) h
      change a.val x - a.val 1 = b.val x - b.val 1 at e; omega
    have e := congrArg (fun v : V G => aug G v) (funext h')
    rw [augVal, augVal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← augVal, ← augVal, show aug G a.val = 0 from a.property,
      show aug G b.val = 0 from b.property, sub_self, eq_comm, mul_eq_zero] at e
    have same := e.resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    exact Subtype.ext (funext (fun x => sub_eq_zero.mp ((h' x).trans same)))
  · intro v; change degMap v = 0 ↔ _; constructor
    · intro z; obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
      change aug G v.val = (Nat.card G : ℤ) * c at hc
      let u : I G :=
        ⟨fun x => v.val x - c, by
          change aug G _ = 0
          rw [augVal, Finset.sum_sub_distrib, ← augVal, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hc, sub_self]⟩
      refine ⟨u, Subtype.ext (funext (fun x => ?_))⟩
      change v.val x - c - (v.val 1 - c) = v.val x; rw [show v.val 1 = 0 from v.property]
      ring
    · rintro ⟨u, rfl⟩; change degMap (normed u.val) = _
      rw [degPr, show aug G u.val = 0 from u.property, Int.cast_zero]
  · intro z; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨normed (pt 1 a), (degPr _).trans (congrArg Int.cast (sumPt _ _))⟩

private noncomputable abbrev trivial (H : Subgroup G) :=
  Rep.trivial ℤ H (ZMod (Nat.card G))

private noncomputable def sequence (H : Subgroup G) : ShortComplex (Rep ℤ H) :=
  ShortComplex.mk (incl H) (mapD H)
    (by
      ext v; change degMap (normed v.val) = 0
      rw [degPr, show aug G v.val = 0 from v.property, Int.cast_zero])

private lemma seqEx (H : Subgroup G) : (sequence H).ShortExact
    where
  mono_f := (Rep.mono_iff_injective _).mpr (exactLI H).1
  epi_g := (Rep.epi_iff_surjective _).mpr (exactLI H).2.2
  exact :=
    ((sequence H).exact_map_iff_of_faithful (forget₂ (Rep ℤ H) (ModuleCat ℤ))).mp
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (exactLI H).2.1)

private lemma inclBound (H : Subgroup G) (v : V G) :
    (incl H).hom ∘ (δv H v) = d₀₁ (jr H) (normed v) := by
  funext h; apply Subtype.ext
  funext x
  change
    v (x * h.val) - v x - (v (1 * h.val) - v 1) =
      v (x * h.val) - v 1 - (v (1 * h.val) - v 1) - (v x - v 1)
  ring

private lemma connecting (H : Subgroup G) (a : ℤ) :
    let X := sequence H
    let v := pt (1 : G) a
    let u : X.X₃.ρ.invariants := ⟨(a : ZMod (Nat.card G)), fun _ => rfl⟩
    δ (seqEx H) 0 1 rfl ((H0Iso X.X₃).inv u) = classI H v := by
  intro X v u; apply δ₀_apply (seqEx H) u (normed v) _ (δv H v) (inclBound H v)
  exact (degPr v).trans (congrArg Int.cast (sumPt _ _))

private lemma killed (H : Subgroup G) :
    map (A := ir H) (B := jr H) (MonoidHom.id H) (incl H) 1 = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  induction z using H1_induction_on with
  | h b =>
    obtain ⟨v, rfl⟩ := auxDelta H b; rw [H1π_comp_map_apply]
    change H1π (jr H) _ = 0; rw [H1π_eq_zero_iff]; exact ⟨normed v, (inclBound H v).symm⟩

private noncomputable abbrev χmap (H : Subgroup G) :
    H1 (jr H) →ₗ[ℤ] (Additive H →+ ZMod (Nat.card G)) :=
  (H1IsoOfIsTrivial (trivial H)).hom.hom.comp (map (MonoidHom.id H) (mapD H) 1).hom

private lemma valχ (H : Subgroup G) (z : cocycles₁ (jr H)) (h : H) :
    χmap H (H1π (jr H) z) (ofMul h) = degMap (z h) := by
  change
    (H1IsoOfIsTrivial (trivial H)).hom (map (MonoidHom.id H) (mapD H) 1 (H1π (jr H) z))
        (ofMul h) =
      _
  rw [H1π_comp_map_apply, H1IsoOfIsTrivial_H1π_apply_apply]; rfl

private lemma injχ (H : Subgroup G) : Function.Injective (χmap H) := by
  apply (LinearMap.ker_eq_bot).mp; apply le_antisymm _ bot_le; intro z hz
  have zero : map (MonoidHom.id H) (mapD H) 1 z = 0 :=
    (H1IsoOfIsTrivial (trivial H)).toLinearEquiv.injective (by rw [map_zero]; exact hz)
  have e :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (mapShortComplex₂_exact (seqEx H) 1)
  obtain ⟨b, hb⟩ := (e z).mp zero
  change map (A := ir H) (B := jr H) (MonoidHom.id H) (incl H) 1 b = z at hb
  rw [killed] at hb; exact hb.symm

private lemma surχ (H : Subgroup G) : Function.Surjective (χmap H) := by
  classical
  intro χ; let n := Nat.card G
  have pos : 0 < (n : ℤ) := by exact_mod_cast (Nat.card_pos (α := G))
  let t (x : G) := (x : G ⧸ H).out
  let h (x : G) : H := ⟨(t x)⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq _)⟩
  let a (x : G) : ℤ := (χ (ofMul (h x))).cast; let c (g : H) : ℤ := (χ (ofMul g)).cast
  have step (x : G) (g : H) :
    ((a (x * g.val) : ℤ) : ZMod n) = (a x : ZMod n) + χ (ofMul g) := by
    have q : (↑(x * g.val) : G ⧸ H) = (x : G ⧸ H) :=
      (QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using g.property)).symm
    have he : h (x * g.val) = h x * g :=
      Subtype.ext
        (by
          change (t (x * g.val))⁻¹ * (x * g.val) = ((t x)⁻¹ * x) * g.val
          rw [show t (x * g.val) = t x from congrArg Quotient.out q, mul_assoc])
    dsimp only [a]
    rw [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, he, ofMul_mul, map_add]
  have div (g : H) (x : G) : (n : ℤ) ∣ a x - a (x * g.val) + c g := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast
    rw [step, show ((c g : ℤ) : ZMod n) = χ (ofMul g) from ZMod.intCast_zmod_cast _]; abel
  let w (g : H) : V G := fun x => (a x - a (x * g.val) + c g) / (n : ℤ)
  have eq (g : H) (x : G) : (n : ℤ) * w g x = a x - a (x * g.val) + c g :=
    Int.mul_ediv_cancel' (div g x)
  let b (g : H) : J G := normed (w g)
  have key (g : H) (x : G) :
    (n : ℤ) * (b g).val x = a x - a (x * g.val) - (a 1 - a g.val) := by
    change _ * (w g x - w g 1) = _; rw [mul_sub, eq, eq, one_mul]; ring
  have coc : b ∈ cocycles₁ (jr H) :=
    (mem_cocycles₁_iff _).mpr
      (fun g l => by
        apply Subtype.ext; funext x
        change
          (b (g * l)).val x = (b l).val (x * g.val) - (b l).val (1 * g.val) + (b g).val x
        apply mul_left_cancel₀ pos.ne'
        rw [mul_add, mul_sub, key, key, key, key, one_mul, Subgroup.coe_mul, mul_assoc]
        ring)
  refine ⟨H1π _ ⟨b, coc⟩, ?_⟩; apply AddMonoidHom.ext; intro g
  rw [show g = ofMul g.toMul from rfl, valχ]; change degMap (normed (w g.toMul)) = _
  rw [degPr]
  have sum : aug G (w g.toMul) = c g.toMul := by
    apply mul_left_cancel₀ pos.ne'
    rw [augVal, Finset.mul_sum]
    simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h := augMove g.toMul.val a; simp only [augVal, move] at h
    rw [h, sub_self, zero_add, Fintype.card_eq_nat_card]
  rw [sum]; exact ZMod.intCast_zmod_cast _

private abbrev S₃ :=
  Equiv.Perm (Fin 3)

private lemma twoChars {H : Type} [Group H] (b : H ≃* S₃) :
    Nat.card (Additive H →+ ZMod 6) = 2 := by
  classical
  let s : S₃ := Equiv.swap 0 1; let t := b.symm s; let X := { x : ZMod 6 // x + x = 0 }
  let val (χ : Additive H →+ ZMod 6) : X :=
    ⟨χ (ofMul t), by
      rw [← map_add]; change χ (ofMul (t * t)) = 0
      rw [show t * t = 1 by apply b.injective; simp [t, s], ofMul_one, map_zero]⟩
  have common (χ : Additive H →+ ZMod 6) (x y : Fin 3) (neq : x ≠ y) :
    χ (ofMul (b.symm (Equiv.swap x y))) = (val χ).val := by
    obtain ⟨g, hg⟩ :=
      isConj_iff.mp (Equiv.Perm.isConj_swap (show (0 : Fin 3) ≠ 1 by decide) neq)
    change _ = χ (ofMul (b.symm s)); rw [← hg]
    simp only [map_mul, map_inv, ofMul_mul, ofMul_inv, map_add, map_neg, s]; abel
  have bi : Function.Bijective val := by
    constructor
    · intro χ ψ eq; apply AddMonoidHom.ext; intro h
      have all (g : S₃) : χ (ofMul (b.symm g)) = ψ (ofMul (b.symm g)) := by
        induction g using Equiv.Perm.swap_induction_on with
        | one => simp
        | swap_mul g x y neq ih =>
          simp only [map_mul, ofMul_mul, map_add, common χ x y neq, common ψ x y neq, eq,
            ih]
      simpa only [b.symm_apply_apply, ofMul_toMul] using all (b h.toMul)
    · intro x; let v (h : H) : ZMod 6 := if Equiv.Perm.sign (b h) = 1 then 0 else x.val
      let χ : Additive H →+ ZMod 6 :=
        { toFun := fun h => v h.toMul,
          map_zero' := by
            change (if Equiv.Perm.sign (b 1) = 1 then 0 else x.val) = 0
            simp,
          map_add' := by
            intro i j; change v (i.toMul * j.toMul) = v i.toMul + v j.toMul
            dsimp only [v]; rw [map_mul, map_mul]
            rcases Int.units_eq_one_or (Equiv.Perm.sign (b i.toMul)) with f | f <;>
                  rcases Int.units_eq_one_or (Equiv.Perm.sign (b j.toMul)) with g | g <;>
                rw [f, g] <;>
              norm_num [x.property] }
      refine ⟨χ, Subtype.ext ?_⟩
      change (if Equiv.Perm.sign (b (b.symm s)) = 1 then 0 else x.val) = x.val
      rw [b.apply_symm_apply, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      norm_num
  rw [Nat.card_congr (Equiv.ofBijective val bi), Nat.card_eq_fintype_card]
  change Fintype.card { x : ZMod 6 // x + x = 0 } = 2; decide +kernel

omit [Fintype G] in
private lemma diagonal : (pr G).ker = Submodule.span ℤ {fun _ : G => (1 : ℤ)} := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
  · intro h; refine ⟨v 1, funext (fun x => ?_)⟩
    have q := congrArg (fun f : J G => f.val x) h; change v x - v 1 = 0 at q
    change v 1 * 1 = v x; rw [mul_one, sub_eq_zero.mp q]
  · rintro ⟨a, rfl⟩; apply Subtype.ext; funext x; change a * 1 - a * 1 = 0; ring

/-- **Cohomology of the inclusion of augmentation into the diagonal quotient.**
In the integral regular permutation lattice of a finite group of order n, the augmentation
kernel embeds into the quotient by constant vectors. The cokernel is cyclic of order n,
via the sum of coordinates modulo n. For every subgroup of order h, the first cohomology
of the kernel is cyclic of order h. That of the diagonal quotient is the character group
with values in the integers modulo n, via the actual cokernel map. The inclusion induces
zero in degree one, and the connecting map takes an integer modulo n to its class modulo h.
For the full symmetric group on three letters the two orders are six and two.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter II, worked example in Remark 1.13 and sequence (15), pp. 62–63, and
augmentation sequence (19), p. 76. The lattice comparison and the induced maps are
deduced here; this is not the quotient of the augmentation ideal by its square. -/
public theorem augmentation_diagonal_lattice_first_cohomology (G : Type) [Group G]
    [Fintype G] (H : Subgroup G) :
    let n := Nat.card G
    let h := Nat.card H
    let V := G → ℤ
    let S : V →ₗ[ℤ] ℤ := ∑ i, LinearMap.proj i
    let I := S.ker
    let J := (LinearMap.proj (R := ℤ) (φ := fun _ : G => ℤ) (1 : G)).ker
    ∃ (q : V →ₗ[ℤ] J) (i : Representation ℤ H I) (j : Representation ℤ H J) (u :
      Rep.of i ⟶ Rep.of j) (v : Rep.of j ⟶ Rep.trivial ℤ H (ZMod n)) (w : u ≫ v = 0),
      let X := ShortComplex.mk u v w
      ∃ ex : X.ShortExact,
        Function.Surjective q ∧
          q.ker = Submodule.span ℤ {fun _ : G => (1 : ℤ)} ∧
            (∀ (x : V) g, (q x).val g = x g - x 1) ∧
              (∀ (a : H) (x : I) (g : G), (i a x).val g = x.val (g * a.val)) ∧
                (∀ (a : H) (x : J) (g : G),
                    (j a x).val g = x.val (g * a.val) - x.val a.val) ∧
                  (∀ x, u.hom x = q x.val) ∧
                    (∀ x, v.hom x = (S x.val : ZMod n)) ∧
                      ∃ (e : ZMod h ≃+ H1 (Rep.of i)) (f :
                        H1 (Rep.of j) ≃+ (Additive H →+ ZMod n)),
                        map (A := Rep.of i) (B := Rep.of j) (MonoidHom.id H) u 1 = 0 ∧
                          (∀ z,
                              f z =
                                (H1IsoOfIsTrivial X.X₃).hom
                                  (map (A := Rep.of j) (B := X.X₃) (MonoidHom.id H) v 1
                                    z)) ∧
                            (∀ a : ℤ,
                                δ ex 0 1 rfl
                                    ((H0Iso X.X₃).inv ⟨(a : ZMod n), fun _ => rfl⟩) =
                                  e a) ∧
                              ((H = ⊤) →
                                Nonempty (G ≃* Equiv.Perm (Fin 3)) →
                                  Nat.card (H1 (Rep.of i)) = 6 ∧
                                    Nat.card (H1 (Rep.of j)) = 2) := by
  classical
  intro n h V S I J; obtain ⟨e, em⟩ := modelI H
  let f := LinearEquiv.ofBijective (χmap H) ⟨injχ H, surχ H⟩
  refine
    ⟨pr G, (ir H).ρ, (jr H).ρ, incl H, mapD H, (sequence H).zero, seqEx H, prSur,
      diagonal, fun _ _ => rfl, fun _ _ _ => rfl, fun a x g => ?_, fun _ => rfl, fun _ =>
      rfl, e, f.toAddEquiv, killed H, fun _ => rfl, ?_, ?_⟩
  · change x.val (g * a.val) - x.val (1 * a.val) = _; rw [one_mul]
  · intro a; exact (connecting H a).trans (by rw [← em, sumPt]; rfl)
  · rintro top ⟨g⟩
    have ec : n = 6 :=
      (Nat.card_congr g.toEquiv).trans (by rw [Nat.card_perm, Nat.card_fin]; decide)
    have eh : H ≃* Equiv.Perm (Fin 3) := top ▸ Subgroup.topEquiv.trans g
    refine
      ⟨(Nat.card_congr e.symm.toEquiv).trans
          ((Nat.card_zmod h).trans
            (Nat.card_congr eh.toEquiv |>.trans
              (by rw [Nat.card_perm, Nat.card_fin]; decide))),
        ?_⟩
    have z := Nat.card_congr f.toEquiv; change _ = Nat.card (Additive H →+ ZMod n) at z
    rw [ec] at z; exact z.trans (twoChars eh)


end groupCohomology
