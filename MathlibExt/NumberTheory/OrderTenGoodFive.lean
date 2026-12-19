/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReduction
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# A sharp rational torsion bound at good reduction above five

## References

* J. S. Milne, *Elliptic Curves*, second edition, Remark 5.8 and Exercise 5.13 in Chapter II.
-/

namespace WeierstrassCurve.Affine
open WeierstrassCurve
local instance tenGoodFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance tenGoodSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev model (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨-7, -18, -36, 0, 0⟩

private abbrev W :=
  (model ℚ).toAffine.baseChange ℚ

private abbrev F (p : ℕ) [Fact p.Prime] :=
  (model (ZMod p)).toAffine.baseChange (ZMod p)

private lemma points :
    ∃ h : W.Nonsingular 72 864, addOrderOf (Point.some 72 864 h) = 10 := by
  have hP : W.Nonsingular 0 0 := by
    norm_num [nonsingular_iff', equation_iff, W, model, baseChange, map]
  have hT : W.Nonsingular (-9 / 4) (81 / 8) := by
    norm_num [nonsingular_iff', equation_iff, W, model, baseChange, map]
  have hQ : W.Nonsingular 18 162 := by
    norm_num [nonsingular_iff', equation_iff, W, model, baseChange, map]
  have hR : W.Nonsingular 72 864 := by
    norm_num [nonsingular_iff', equation_iff, W, model, baseChange, map]
  let P := Point.some 0 0 hP; let Q := Point.some 18 162 hQ
  let T := Point.some (-9 / 4) (81 / 8) hT
  have dbl : P + P = Q := by
    rw [show P + P = _ from
        Point.add_self_of_Y_ne (h₁ := hP) (by norm_num [W, model, baseChange, map, negY])]
    change Point.some _ _ _ = Point.some _ _ _
    rw [Point.some.injEq]
    norm_num [W, model, baseChange, map, slope, addX, addY, negAddY, negY]
  have three : Q + P = -Q := by
    rw [show Q + P = _ from Point.add_of_X_ne (h₁ := hQ) (h₂ := hP) (by decide),
      show -Q = _ from Point.neg_some hQ, Point.some.injEq]
    norm_num [W, model, baseChange, map, slope, addX, addY, negAddY, negY]
  have five : addOrderOf P = 5 :=
    addOrderOf_eq_prime
      (by
        calc
          5 • P = (P + P + P) + (P + P) := by abel
          _ = 0 := by rw [dbl, three, neg_add_cancel])
      (Point.some_ne_zero hP)
  have negT : -T = T := by
    change -Point.some _ _ _ = Point.some _ _ _
    rw [Point.neg_some, Point.some.injEq]; norm_num [W, model, baseChange, map, negY]
  have two : addOrderOf T = 2 :=
    addOrderOf_eq_prime
      (by rw [two_nsmul]; exact (congrArg (· + T) negT).symm.trans (neg_add_cancel T))
      (Point.some_ne_zero hT)
  have add : P + T = Point.some 72 864 hR := by
    rw [show P + T = _ from Point.add_of_X_ne (h₁ := hP) (h₂ := hT) (by norm_num),
      Point.some.injEq]
    norm_num [W, model, baseChange, map, slope, addX, addY, negAddY, negY]
  refine ⟨hR, ?_⟩
  rw [← add,
    (AddCommute.all P T).addOrderOf_add_eq_mul_addOrderOf_of_coprime
      (by rw [five, two]; decide),
    five, two]

private lemma count5 : Nat.card (F 5).Point = 10 := by
  have el' : (F 5).Δ ≠ 0 := by decide +kernel
  let el : (F 5).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr el')
  rw [natCard_point_eq_natCard_affineSolutions_add_one]
  have e :
    { xy : ZMod 5 × ZMod 5 // (F 5).Equation xy.1 xy.2 } ≃
      { xy : ZMod 5 × ZMod 5 //
        xy.2 ^ 2 - 7 * xy.1 * xy.2 - 36 * xy.2 = xy.1 ^ 3 - 18 * xy.1 ^ 2 } :=
    Equiv.subtypeEquivRight
      (fun xy => by
        rw [equation_iff]
        change
          (_ ^ 2 + (-7) * _ * _ + (-36) * _) = (_ ^ 3 + (-18) * _ ^ 2 + 0 * _ + 0) ↔ _
        ring_nf)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide +kernel

private lemma count7 : Nat.card (F 7).Point = 10 := by
  have el' : (F 7).Δ ≠ 0 := by decide +kernel
  let el : (F 7).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr el')
  rw [natCard_point_eq_natCard_affineSolutions_add_one]
  have e :
    { xy : ZMod 7 × ZMod 7 // (F 7).Equation xy.1 xy.2 } ≃
      { xy : ZMod 7 × ZMod 7 //
        xy.2 ^ 2 - 7 * xy.1 * xy.2 - 36 * xy.2 = xy.1 ^ 3 - 18 * xy.1 ^ 2 } :=
    Equiv.subtypeEquivRight
      (fun xy => by
        rw [equation_iff]
        change
          (_ ^ 2 + (-7) * _ * _ + (-36) * _) = (_ ^ 3 + (-18) * _ ^ 2 + 0 * _ + 0) ↔ _
        ring_nf)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide +kernel

private lemma counts (p : ℕ) [Fact p.Prime] (hp : p = 5 ∨ p = 7) :
    Nat.card (F p).Point = 10 := by
  rcases hp with rfl | rfl
  · exact count5
  · exact count7

private noncomputable def localRing (p : ℕ) [Fact p.Prime] : ValuationSubring ℚ :=
  { (PadicInt.subring p).comap (Rat.castHom ℚ_[p]) with
    mem_or_inv_mem' := fun x => by
      change ‖(x : ℚ_[p])‖ ≤ 1 ∨ ‖((x⁻¹ : ℚ) : ℚ_[p])‖ ≤ 1
      rw [Rat.cast_inv, norm_inv]
      by_cases h : ‖(x : ℚ_[p])‖ ≤ 1
      · exact Or.inl h
      · exact Or.inr (inv_le_one_of_one_le₀ (le_of_not_ge h)) }

private noncomputable def residue (p : ℕ) [Fact p.Prime] : localRing p →+* ZMod p :=
  PadicInt.toZMod.comp
    (show localRing p →+* ℤ_[p] from
      { toFun := fun x => ⟨(x.val : ℚ_[p]), x.property⟩,
        map_zero' := Subtype.ext (Rat.cast_zero), map_one' := Subtype.ext (Rat.cast_one),
        map_add' := fun _ _ => Subtype.ext (Rat.cast_add ..),
        map_mul' := fun _ _ => Subtype.ext (Rat.cast_mul ..) })

private lemma unitAt (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : p.Coprime n) :
    (n : ℚ) ∉ (localRing p).nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, not_or]
  refine
    ⟨by
      intro e; have := Nat.cast_eq_zero.mp e; subst n
      exact (Fact.out (p := p.Prime)).ne_one (by simpa using hn), ?_⟩
  change ¬¬‖(((n : ℚ)⁻¹ : ℚ) : ℚ_[p])‖ ≤ 1; simp [Padic.norm_natCast_eq_one_iff.mpr hn]

private lemma red (p : ℕ) [Fact p.Prime] (hp : p = 5 ∨ p = 7) (n : ℕ) (hn : p.Coprime n) :
    ∃ f : Submodule.torsionBy ℤ W.Point n →+ (F p).Point, Function.Injective f := by
  let O := localRing p
  have dc : (model ℚ).Δ = -228637728 := by decide +kernel
  have C : p.Coprime 228637728 := by rcases hp with rfl | rfl <;> decide
  have hu := unitAt p _ C
  have hg : (model ℚ).IsGoodModel O := by
    constructor
    · exact intCast_mem O (-7)
    · exact intCast_mem O (-18)
    · exact intCast_mem O (-36)
    · exact O.zero_mem
    · exact O.zero_mem
    · rw [dc]; change O.valuation (-(228637728 : ℚ)) = 1; rw [Valuation.map_neg]
      apply le_antisymm
      · exact (O.valuation_le_one_iff _).mpr (natCast_mem O 228637728)
      · exact le_of_not_gt hu
  let ρ := residue p
  have he : hg.model.toAffine.map ρ = F p := by
    ext <;> change ρ _ = _ <;>
      first
      | change ρ (-7) = -7; simp [map_ofNat]
      | change ρ (-18) = -18; simp [map_ofNat]
      | change ρ (-36) = -36; simp [map_ofNat]
      | change ρ 0 = 0; exact map_zero _
  let g := hg.reduceTorsion he (unitAt p n hn)
  exact
    ⟨(Submodule.torsionBy ℤ (F p).Point n).toAddSubgroup.subtype.comp g,
      Subtype.val_injective.comp (hg.reduceTorsion_injective he _)⟩

private lemma orderBound (x : W.Point) (hx : IsOfFinAddOrder x) : addOrderOf x ∣ 10 := by
  have compare (p : ℕ) [Fact p.Prime] (hp : p = 5 ∨ p = 7) (y : W.Point)
    (hy : p.Coprime (addOrderOf y)) : addOrderOf y ∣ 10 := by
    obtain ⟨f, inj⟩ := red p hp _ hy
    let v : Submodule.torsionBy ℤ W.Point (addOrderOf y) :=
      ⟨y, by rw [Submodule.mem_torsionBy_iff, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
    have h := addOrderOf_dvd_natCard (f v)
    rw [counts p hp, addOrderOf_injective _ inj] at h
    exact
      (AddSubgroup.addOrderOf_coe (H := (Submodule.torsionBy ℤ W.Point _).toAddSubgroup)
          v) ▸
        h
  apply compare 7 (Or.inr rfl) x
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr; intro dv
  let y := (addOrderOf x / 7) • x
  have ey : addOrderOf y = 7 := by
    rw [show y = (addOrderOf x / 7) • x from rfl,
      addOrderOf_nsmul_of_dvd
        (Nat.ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd hx.addOrderOf_pos dv) (by decide)))
        (Nat.div_dvd_of_dvd dv),
      Nat.div_div_self dv hx.addOrderOf_pos.ne']
  have impossible := compare 5 (Or.inl rfl) y (by rw [ey]; decide)
  rw [ey] at impossible; contradiction

/-- **Rational torsion of order ten attains the bound at a good prime five.**
The curve $y^2-7xy-36y=x^3-18x^2$ has exactly ten rational torsion points. The point (72,864)
generates them; reduction at each of five and seven gives a curve with ten points.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), Chapter II, Remark 5.8, p. 66, and complement 5.11, p. 68. The curve is posed as an exercise in Exercise 5.13, p. 69. The generator, both reductions and the sharpness witness are derived here, the injectivity of reduction on torsion prime to the residue characteristic being taken as known.
-/
public theorem rational_order_ten_sharp_at_good_reduction_five :
    let E := (⟨-7, -18, -36, 0, 0⟩ : WeierstrassCurve ℚ).toAffine.baseChange ℚ
    (∃ h : E.Nonsingular 72 864,
        addOrderOf (Point.some 72 864 h) = 10 ∧
          ∃ e : ZMod 10 ≃+ AddCommGroup.torsion E.Point,
            (e 1).val = Point.some 72 864 h) ∧
      (let C := (⟨-7, -18, -36, 0, 0⟩ : WeierstrassCurve (ZMod 5)).toAffine;
        C.Δ ≠ 0 ∧ Nat.card C.Point = 10) ∧
        (let C := (⟨-7, -18, -36, 0, 0⟩ : WeierstrassCurve (ZMod 7)).toAffine;
        C.Δ ≠ 0 ∧ Nat.card C.Point = 10) := by
  intro E
  obtain ⟨h, order⟩ := points; let G := AddCommGroup.torsion W.Point
  let g : G := ⟨Point.some 72 864 h, addOrderOf_pos_iff.mp (order ▸ by decide)⟩
  have og : addOrderOf g = 10 := (AddSubgroup.addOrderOf_coe g).symm.trans order
  obtain ⟨f, inj⟩ := red 7 (Or.inr rfl) 10 (by decide)
  let i : G → Submodule.torsionBy ℤ W.Point 10 := fun x =>
    ⟨x.val, by
      rw [Submodule.mem_torsionBy_iff]
      exact_mod_cast addOrderOf_dvd_iff_nsmul_eq_zero.mp (orderBound x.val x.prop)⟩
  have ii : Function.Injective i := fun _ _ e =>
    Subtype.ext (congrArg (fun t : Submodule.torsionBy ℤ W.Point 10 => t.val) e)
  let fin := Finite.of_injective (f ∘ i) (inj.comp ii)
  have bound :=
    (Nat.card_le_card_of_injective _ (inj.comp ii)).trans_eq (counts 7 (Or.inr rfl))
  let S := AddSubgroup.zmultiples g
  have onto :=
    (Subtype.val_injective (p := fun t : G => t ∈ S)).bijective_of_nat_card_le
      (by rw [Nat.card_zmultiples, og]; exact bound)
  have all (v : G) : v ∈ S := by obtain ⟨w, rfl⟩ := onto.2 v; exact w.prop
  let e :=
    zmodAddEquivOfGenerator all
      ((addOrderOf_eq_card_of_forall_mem_zmultiples all).symm.trans og)
  refine ⟨⟨h, order, e, ?_⟩, ⟨by decide +kernel, ?_⟩, by decide +kernel, ?_⟩
  · exact congrArg Subtype.val (zmodAddEquivOfGenerator_apply_one ..)
  · have e : F 5 = (model (ZMod 5)).toAffine := by ext <;> decide +kernel
    exact e ▸ count5
  · have e : F 7 = (model (ZMod 7)).toAffine := by ext <;> decide +kernel
    exact e ▸ count7


end WeierstrassCurve.Affine
