/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic

/-!
# Cubic twists of the binary supersingular cubic over extensions of four elements
-/

namespace WeierstrassCurve
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
private abbrev model {k : Type*} [Field k] (c : k) : Affine k :=
  ⟨0, 0, c, 0, 0⟩

private lemma eqn {k : Type*} [Field k] (c x y : k) :
    (model c).Equation x y ↔ y ^ 2 + c * y = x ^ 3 := by
  rw [equation_iff]; dsimp [model]
  constructor <;> intro e <;> linear_combination e

private lemma scale {k : Type*} [Field k] {c : k} (hc : c ≠ 0) (x y : k) :
    y ^ 2 + y = c * x ^ 3 ↔ (model c).Equation (c * x) (c * y) := by
  rw [eqn]; constructor
  · intro h; linear_combination c ^ 2 * h
  · intro h; apply mul_left_cancel₀ (pow_ne_zero 2 hc); linear_combination h

private lemma binaryDouble {k : Type*} [Field k] [CharP k 2] [DecidableEq k] {x y : k}
    (h : (model (1 : k)).Nonsingular x y) :
    ∃ h' : (model (1 : k)).Nonsingular (x ^ 4) (y ^ 4),
      -(2 • (Affine.Point.some x y h)) = Affine.Point.some _ _ h' := by
  have ch : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have curve : y ^ 2 + y = x ^ 3 := by simpa using (eqn _ _ _).mp h.1
  have h' : (model (1 : k)).Nonsingular (x ^ 4) (y ^ 4) := by
    rw [Affine.nonsingular_iff', eqn]; constructor
    · have e := congrArg (frobenius k 2) (congrArg (frobenius k 2) curve)
      simp only [map_add, map_pow] at e
      change ((y ^ 2) ^ 2) ^ 2 + (y ^ 2) ^ 2 = ((x ^ 2) ^ 2) ^ 3 at e
      convert e using 1 <;> ring
    · right; simp [ch]
  refine ⟨h', ?_⟩
  have negy : (model (1 : k)).negY x y ≠ y := by
    dsimp [Affine.negY, model]; intro e
    apply one_ne_zero (α := k); linear_combination -e - y * ch
  rw [two_nsmul, add_self_of_Y_ne negy.symm, neg_some, some.injEq]
  have sl : (model (1 : k)).slope x x y y = x ^ 2 := by
    have neq : y ≠ -y - 1 := by simpa [Affine.negY] using negy.symm
    have den : y - (-y - 1) = 1 := by linear_combination y * ch
    simp [Affine.slope, neq, den, show (3 : k) = 1 by linear_combination ch]
  have xx : (model (1 : k)).addX x x (x ^ 2) = x ^ 4 := by
    dsimp [Affine.addX, model]
    linear_combination -x * ch
  rw [sl]; constructor
  · exact xx
  · simp only [Affine.addY, Affine.negAddY, Affine.negY, xx]
    linear_combination (norm := ring_nf)
      -(x ^ 3 + y ^ 2 + y) * curve + (y ^ 3 + y ^ 2 - x ^ 3 + y) * ch - curve

private abbrev U (m : ℤ) :=
  ZMod (m ^ 2 + m + 1).natAbs

private lemma normZero (m : ℤ) : ((m : U m) ^ 2 + (m : U m) + 1) = 0 := by
  have d : ((m ^ 2 + m + 1).natAbs : ℤ) ∣ m ^ 2 + m + 1 := Int.natAbs_dvd_self
  have h : ((m ^ 2 + m + 1 : ℤ) : U m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d
  push_cast at h; exact h

private def rot {R : Type*} [CommRing R] (v : R × R) : R × R :=
  (-v.2, v.1 - v.2)

private lemma rot2 {R : Type*} [CommRing R] (x y : R) : rot (rot (x, y)) = (y - x, -x) :=
  by simp [rot]; ring

private lemma rot3 {R : Type*} [CommRing R] (v : R × R) : rot (rot (rot v)) = v := by
  rcases v with ⟨x, y⟩; rw [rot2]; simp [rot]

private def rotateHom {R : Type*} [CommRing R] : R × R →+ R × R
    where
  toFun := rot
  map_zero' := by simp [rot]
  map_add' := by rintro ⟨x, y⟩ ⟨s, t⟩; apply Prod.ext <;> simp [rot] <;> ring

private noncomputable def action (m : ℤ) (b : Bool) : U m × U m →+ U m × U m :=
  m • (if b then rotateHom.comp rotateHom else rotateHom)

private noncomputable abbrev fixedPair (m : ℤ) (b : Bool) : AddSubgroup (U m × U m) :=
  (action m b - AddMonoidHom.id _).ker

private lemma fixedIff (m : ℤ) (b : Bool) (x y : U m) :
    (x, y) ∈ fixedPair m b ↔ if b then y = -(m : U m) * x else x = -(m : U m) * y := by
  change (action m b (x, y) - (x, y) = 0) ↔ _; rw [sub_eq_zero]; cases b
  · change (m • (-y, x - y) = (x, y)) ↔ x = -↑m * y; rw [Prod.ext_iff]
    simp only [Prod.smul_mk, zsmul_eq_mul]
    change ((m : U m) * (-y) = x ∧ (m : U m) * (x - y) = y) ↔ _; constructor
    · intro h; linear_combination -h.1
    · rintro rfl; constructor
      · ring
      · linear_combination -y * normZero m
  · change (m • rot (rot (x, y)) = (x, y)) ↔ y = -↑m * x; rw [rot2, Prod.ext_iff]
    simp only [Prod.smul_mk, zsmul_eq_mul]
    change ((m : U m) * (y - x) = x ∧ (m : U m) * (-x) = y) ↔ _; constructor
    · intro h; linear_combination -h.2
    · rintro rfl; constructor
      · linear_combination -x * normZero m
      · ring

private noncomputable def solvePair (m : ℤ) (b : Bool) : fixedPair m b ≃+ U m := by
  cases b
  · exact
      { toFun := fun z => z.val.2,
        invFun := fun t => ⟨(-(m : U m) * t, t), (fixedIff m false _ _).mpr rfl⟩,
        left_inv := fun z =>
          Subtype.ext (Prod.ext ((fixedIff m false _ _).mp z.prop).symm rfl),
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  · exact
      { toFun := fun z => z.val.1,
        invFun := fun t => ⟨(t, -(m : U m) * t), (fixedIff m true _ _).mpr rfl⟩,
        left_inv := fun z =>
          Subtype.ext (Prod.ext rfl ((fixedIff m true _ _).mp z.prop).symm),
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }

private abbrev point {k : Type*} [Field k] [DecidableEq k] (c : k) :=
  (model c).Point

private def coords {k : Type*} [Field k] [DecidableEq k] {c : k} :
    point c → Option (k × k)
  | .zero => none
  | .some x y _ => some (x, y)

private lemma coordsInj {k : Type*} [Field k] [DecidableEq k] {c : k} :
    Function.Injective (@coords k _ _ c) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, t, g⟩) eq <;> simp_all [coords]

private lemma coordsF {k : Type*} [Field k] [CharP k 2] [DecidableEq k]
    (a : point (1 : k)) :
    coords ((-2 : ℤ) • a) = (coords a).map (fun t => (t.1 ^ 4, t.2 ^ 4)) := by
  cases a with
  | zero => change coords ((-2 : ℤ) • (0 : point (1 : k))) = none; rw [smul_zero]; rfl
  | some x y h =>
    obtain ⟨h', eq⟩ := binaryDouble h
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, neg_smul, natCast_zsmul, eq]; rfl

private lemma coordsFn {k : Type*} [Field k] [CharP k 2] [DecidableEq k] (n : ℕ)
    (a : point (1 : k)) :
    coords (((-2 : ℤ) ^ n) • a) =
      (coords a).map (fun t => (t.1 ^ (4 ^ n), t.2 ^ (4 ^ n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, coordsF, ih, Option.map_map]
    apply congrArg (fun f : k × k → k × k => (coords a).map f); funext t
    simp [pow_mul, pow_succ (4 : ℕ)]

private lemma rotN {k : Type*} [Field k] [DecidableEq k] (c : k)
    (r : point (1 : k) →+ point (1 : k))
    (cr : ∀ z, coords (r z) = (coords z).map (fun t => (c * t.1, t.2))) (n : ℕ)
    (z : point (1 : k)) :
    coords (r^[n] z) = (coords z).map (fun t => (c ^ n * t.1, t.2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cr, ih, Option.map_map]; congr 1
    funext t; simp [pow_succ]; ring

private lemma twistDescent {k K : Type} [Field k] [Field K] [CharP k 2] [CharP K 2]
    [DecidableEq k] [DecidableEq K] (ι : k →+* K) (n : ℕ)
    (base : ∀ z : K, z ^ (4 ^ n) = z ↔ z ∈ Set.range ι) (c : k) (cc : c ^ 3 = 1) (t : K)
    (tt : t ^ 3 = ι c) (i : point c →+ point (1 : K)) (r : point (1 : K) →+ point (1 : K))
    (ci :
      ∀ z, coords (i z) = (coords z).map (fun q => (t * ι q.1 / (ι c), ι q.2 / (ι c))))
    (cr : ∀ z, coords (r z) = (coords z).map (fun q => (ι c * q.1, q.2))) :
    Function.Injective i ∧ (∀ z, z ∈ i.range ↔ ((-2 : ℤ) ^ n) • z = r^[n] z) := by
  have cn : c ≠ 0 := by intro eq; rw [eq] at cc; simp at cc
  have nz : ι c ≠ 0 := fun z => cn (ι.injective (z.trans ι.map_zero.symm))
  have tn : t ≠ 0 := by
    intro z; rw [z, zero_pow (by decide : 3 ≠ 0)] at tt
    exact nz tt.symm
  have cp : ∀ a : k, (ι a) ^ (4 ^ n) = ι a := fun a => (base _).mpr ⟨a, rfl⟩
  have t4 : t ^ 4 = ι c * t := by rw [← tt]; ring
  have c4 : (ι c) ^ 4 = ι c := by rw [pow_succ, ← map_pow, cc, map_one, one_mul]
  have tp (m : ℕ) : t ^ (4 ^ m) = ι c ^ m * t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, mul_pow, t4, ← pow_mul, mul_comm m 4, pow_mul, c4,
        pow_succ]
      ring
  have eqv (x y : K) :
    (x ^ (4 ^ n) = ι c ^ n * x ∧ y ^ (4 ^ n) = y) ↔
      ∃ X Y : k, x = t * ι X / ι c ∧ y = ι Y / ι c := by
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨X, ex⟩ :=
        (base (x * ι c / t)).mp (by rw [div_pow, mul_pow, hx, cp, tp]; field_simp)
      obtain ⟨Y, ey⟩ := (base (y * ι c)).mp (by rw [mul_pow, hy, cp])
      exact ⟨X, Y, by rw [ex]; field_simp, by rw [ey]; field_simp⟩
    · rintro ⟨X, Y, rfl, rfl⟩; rw [div_pow, div_pow, mul_pow, tp, cp, cp, cp]
      constructor <;> ring
  have inj : Function.Injective i := by
    intro a b eq; apply coordsInj
    have h := congrArg coords eq; rw [ci, ci] at h; apply Option.map_injective _ h
    rintro ⟨x, y⟩ ⟨z, w⟩ e
    exact
      Prod.ext
        (ι.injective (mul_left_cancel₀ tn ((div_left_inj₀ nz).mp (congrArg Prod.fst e))))
        (ι.injective ((div_left_inj₀ nz).mp (congrArg Prod.snd e)))
  refine ⟨inj, ?_⟩; intro z; rw [← coordsInj.eq_iff, coordsFn, rotN _ _ cr]
  cases z with
  | zero => exact ⟨fun _ => rfl, fun _ => ⟨0, i.map_zero⟩⟩
  | some x y h =>
    change _ ↔ Option.some (_, _) = Option.some (_, _)
    rw [Option.some.injEq, Prod.mk.injEq, eqv]
    constructor
    · rintro ⟨a, ha⟩; have e := congrArg coords ha; rw [ci] at e
      cases a with
      | zero => contradiction
      | some X Y ht =>
        exact
          ⟨X, Y, (congrArg Prod.fst (Option.some.inj e)).symm,
            (congrArg Prod.snd (Option.some.inj e)).symm⟩
    · rintro ⟨X, Y, ex, ey⟩
      change x = t * ι X / ι c at ex; change y = ι Y / ι c at ey
      have orig : Y ^ 2 + c * Y = X ^ 3 := by
        apply ι.injective
        rw [map_add, map_mul, map_pow, map_pow]; have curve := (eqn _ _ _).mp h.1
        rw [ex, ey, one_mul] at curve; field_simp at curve; rw [← tt] at curve ⊢
        field_simp at curve ⊢; linear_combination curve
      have ns : (model c).Nonsingular X Y := by
        rw [nonsingular_iff', eqn]
        exact
          ⟨orig,
            Or.inr
              (by
                change 2 * Y + 0 * X + c ≠ 0
                rw [show (2 : k) = 0 from CharP.cast_eq_zero k 2]; simpa using cn)⟩
      exact
        ⟨.some X Y ns,
          coordsInj
            (by rw [ci]; change Option.some (_, _) = Option.some (x, y); rw [← ex, ← ey])⟩

private def killed {G : Type*} [AddCommGroup G] (d : ℕ) : AddSubgroup G :=
  ((d : ℤ) • AddMonoidHom.id G).ker

private lemma memKilled {G : Type*} [AddCommGroup G] (d : ℕ) (z : G) :
    z ∈ killed d ↔ (d : ℤ) • z = 0 :=
  Iff.rfl

private lemma absKill {G : Type*} [AddCommGroup G] (a : ℤ) (z : G) :
    z ∈ killed a.natAbs ↔ a • z = 0 := by
  rw [memKilled, ← addOrderOf_dvd_iff_zsmul_eq_zero, ← addOrderOf_dvd_iff_zsmul_eq_zero]
  exact Int.dvd_natAbs

private noncomputable def ontoSub {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (S : AddSubgroup H) (inj : Function.Injective f)
    (eq : ∀ y, y ∈ f.range ↔ y ∈ S) : G ≃+ S :=
  AddEquiv.ofBijective (f.codRestrict S (fun x => (eq _).mp ⟨x, rfl⟩))
    ⟨fun _ _ h => inj (congrArg Subtype.val h), fun y => by
      obtain ⟨x, h⟩ := (eq _).mpr y.prop; exact ⟨x, Subtype.ext h⟩⟩

private lemma oddNorm (m : ℤ) (hm : Even m) :
    Odd (m ^ 2 + m + 1).natAbs ∧ Odd (m - 1).natAbs := by
  obtain ⟨k, rfl⟩ := hm
  rw [Int.natAbs_odd, Int.natAbs_odd]; exact ⟨⟨2 * k ^ 2 + k, by ring⟩, ⟨k - 1, by ring⟩⟩

private lemma positiveNorm (m : ℤ) : 0 < m ^ 2 + m + 1 := by
  nlinarith [sq_nonneg (2 * m + 1)]

private lemma repeat3 {G : Type*} (r : G → G) (r3 : ∀ z, r (r (r z)) = z) (n : ℕ)
    (z : G) : r^[n] z = r^[n % 3] z := by
  have iden : r^[3] = id := funext r3
  nth_rw 1 [← Nat.mod_add_div n 3]
  rw [Function.iterate_add_apply, Function.iterate_mul, iden]; simp

private lemma scalar {A G : Type*} [AddCommGroup A] [AddCommGroup G] (m : ℤ) (f : A →+ G)
    (inj : Function.Injective f) (range : ∀ z, z ∈ f.range ↔ m • z = z)
    (e : killed (G := G) (m - 1).natAbs ≃+ ZMod (m - 1).natAbs × ZMod (m - 1).natAbs) :
    Nonempty (A ≃+ ZMod (m - 1).natAbs × ZMod (m - 1).natAbs) := by
  have h (z : G) : z ∈ f.range ↔ z ∈ killed (m - 1).natAbs := by
    rw [range, absKill, sub_smul, one_smul, sub_eq_zero]
  exact ⟨(ontoSub f _ inj h).trans e⟩

private lemma cyclic {A G : Type*} [AddCommGroup A] [AddCommGroup G] (m : ℤ) (f : A →+ G)
    (inj : Function.Injective f) (r : G →+ G) (r3 : ∀ z, r (r (r z)) = z)
    (trace : ∀ z, r (r z) + r z + z = 0) (b : Bool)
    (range : ∀ z, z ∈ f.range ↔ m • z = (if b then r z else r (r z)))
    (e : killed (G := G) (m ^ 2 + m + 1).natAbs ≃+ U m × U m)
    (rotation :
      ∀ a : killed (G := G) (m ^ 2 + m + 1).natAbs,
        ∀ h : r a.val ∈ killed (m ^ 2 + m + 1).natAbs, e ⟨r a.val, h⟩ = rot (e a)) :
    Nonempty (A ≃+ U m) := by
  let N := (m ^ 2 + m + 1).natAbs; let T := killed (G := G) N
  have kill (z : G) (h : z ∈ f.range) : z ∈ T := by
    rw [absKill]; have v := (range z).mp h
    rw [add_smul, add_smul, one_smul, pow_two, mul_smul]; cases b
    · change m • z = r (r z) at v; rw [v, ← map_zsmul, ← map_zsmul, v, r3]
      have h := trace z; abel_nf at h ⊢; exact h
    · change m • z = r z at v; rw [v, ← map_zsmul, v]; exact trace z
  have st (a : T) : r a.val ∈ T := by
    rw [memKilled, ← map_zsmul, (memKilled _ _).mp a.prop, r.map_zero]
  let R : T →+ T := r.restrict (by intro x hx; exact st ⟨x, hx⟩)
  have valR (a : T) : (R a).val = r a.val := rfl
  have rotR (a : T) : e (R a) = rot (e a) := rotation a (st a)
  have rotRR (a : T) : e (R (R a)) = rot (rot (e a)) := by rw [rotR, rotR]
  have equival (a : T) : a.val ∈ f.range ↔ e a ∈ fixedPair m b := by
    rw [range]; change _ ↔ action m b (e a) - (e a) = 0; rw [sub_eq_zero]; cases b
    · change m • a.val = r (r a.val) ↔ m • rot (e a) = e a
      rw [← rotR, ← map_zsmul, e.injective.eq_iff]; change _ ↔ (m • R a : T) = a
      rw [Subtype.ext_iff]; change _ ↔ m • r a.val = a.val; rw [← map_zsmul]
      exact
        ⟨fun h => h ▸ r3 _, fun h => by
          have t := congrArg (fun x => r (r x)) h
          simpa only [r3] using t⟩
    · change m • a.val = r a.val ↔ m • rot (rot (e a)) = e a
      rw [← rotRR, ← map_zsmul, e.injective.eq_iff, Subtype.ext_iff]
      change _ ↔ m • r (r a.val) = a.val; rw [← map_zsmul, ← map_zsmul]
      exact
        ⟨fun h => h ▸ r3 _, fun h => by have t := congrArg r h; simpa only [r3] using t⟩
  let lift := f.codRestrict T (fun x => kill _ ⟨x, rfl⟩)
  let F := e.toAddMonoidHom.comp lift
  have finj : Function.Injective F :=
    e.injective.comp (fun x y h => inj (congrArg Subtype.val h))
  have rangeF (q : U m × U m) : q ∈ F.range ↔ q ∈ fixedPair m b := by
    obtain ⟨a, rfl⟩ := e.surjective q; rw [← equival]; constructor
    · rintro ⟨x, h⟩; exact ⟨x, congrArg Subtype.val (e.injective h)⟩
    · rintro ⟨x, h⟩; exact ⟨x, congrArg e (Subtype.ext h : lift x = a)⟩
  exact ⟨(ontoSub F _ finj rangeF).trans (solvePair m b)⟩

private lemma cubicTrace {K : Type*} [Field K] [CharP K 2] [DecidableEq K] (c : K)
    (hc : c ^ 3 = 1) (ne : c ≠ 1) (r : point (1 : K) →+ point (1 : K))
    (cr : ∀ z, coords (r z) = (coords z).map (fun q => (c * q.1, q.2)))
    (z : point (1 : K)) : r (r z) + r z + z = 0 := by
  have c0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have eq : c ^ 2 + c + 1 = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination hc
  cases z with
  | zero => change r (r 0) + r 0 + (0 : point (1 : K)) = 0; simp
  | some x y h =>
    let a := Affine.Point.some x y h
    have ns (u : K) (e : u ^ 3 = x ^ 3) : (model (1 : K)).Nonsingular u y := by
      rw [nonsingular_iff', eqn]
      exact
        ⟨e ▸ (eqn _ _ _).mp h.1,
          Or.inr
            (by
              change 2 * y + 0 * u + 1 ≠ 0
              rw [show (2 : K) = 0 from CharP.cast_eq_zero K 2]; simp)⟩
    let h1 := ns (c * x) (by rw [mul_pow, hc, one_mul])
    let h2 := ns (c * (c * x)) (by rw [mul_pow, mul_pow, hc, one_mul, one_mul])
    have e1 : r a = .some _ _ h1 := coordsInj (by rw [cr]; rfl)
    have e2 : r (r a) = .some _ _ h2 := coordsInj (by rw [cr, e1]; rfl)
    change r (r a) + r a + a = 0; by_cases h0 : x = 0
    · have one : r a = a :=
        coordsInj
          (by
            rw [cr]; change Option.some (c * x, y) = Option.some (x, y)
            rw [h0, mul_zero])
      rw [one, one, ← two_nsmul]; have form := (eqn _ _ _).mp h.1
      rw [h0, zero_pow (by decide : 3 ≠ 0), one_mul] at form
      have yz : y = 0 ∨ y = -1 := by
        have p : y * (y + 1) = 0 := by linear_combination form
        exact (mul_eq_zero.mp p).imp_right (fun h => eq_neg_of_add_eq_zero_left h)
      obtain ⟨hh, dd⟩ := binaryDouble h
      have gy : y ^ 4 = y := by
        rcases yz with eq | eq <;> rw [eq] <;> norm_num
        linear_combination CharP.cast_eq_zero K 2
      have aa : -(2 • a) = a :=
        dd.trans (by rw [Affine.Point.some.injEq]; exact ⟨by simp [h0], gy⟩)
      exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp aa)
    · rw [e2, e1, add_assoc]
      have diff : c * x ≠ x := fun e =>
        ne (mul_right_cancel₀ h0 (e.trans (one_mul x).symm))
      have line := Affine.Point.add_of_X_ne (h₁ := h1) (h₂ := h) diff
      have sl : (model (1 : K)).slope (c * x) x y y = 0 := by simp [Affine.slope, diff]
      have ax : (model (1 : K)).addX (c * x) x 0 = c * (c * x) := by
        dsimp [Affine.addX, model]; linear_combination -x * eq
      rw [show a = .some x y h from rfl, line, add_eq_zero_iff_eq_neg, neg_some,
        Affine.Point.some.injEq, sl]
      refine ⟨ax.symm, ?_⟩; simp [Affine.addY, Affine.negAddY, Affine.negY]

private lemma groupLaw {k K : Type} [Field k] [Field K] [CharP k 2] [CharP K 2]
    [DecidableEq k] [DecidableEq K] (ι : k →+* K) (n : ℕ) (hn : 0 < n)
    (base : ∀ z : K, z ^ (4 ^ n) = z ↔ z ∈ Set.range ι) (c : k) (cc : c ^ 3 = 1) (t : K)
    (tt : t ^ 3 = ι c) (i : point c →+ point (1 : K)) (r : point (1 : K) →+ point (1 : K))
    (ci :
      ∀ z, coords (i z) = (coords z).map (fun q => (t * ι q.1 / (ι c), ι q.2 / (ι c))))
    (cr : ∀ z, coords (r z) = (coords z).map (fun q => (ι c * q.1, q.2)))
    (T :
      ∀ d : ℕ,
        Odd d →
          ∃ e : killed (G := point (1 : K)) d ≃+ ZMod d × ZMod d,
            c ≠ 1 →
              ∀ a : killed (G := point (1 : K)) d,
                ∀ ha : r a.val ∈ killed d, e ⟨r a.val, ha⟩ = rot (e a)) :
    let m := (-2 : ℤ) ^ n
    (c = 1 ∨ 3 ∣ n → Nonempty (point c ≃+ ZMod (m - 1).natAbs × ZMod (m - 1).natAbs)) ∧
      (c ≠ 1 → ¬3 ∣ n → Nonempty (point c ≃+ U m)) := by
  intro m; have even : Even m := (by decide : Even (-2 : ℤ)).pow_of_ne_zero hn.ne'
  have odds := oddNorm m even
  obtain ⟨inj, rg⟩ := twistDescent ι n base c cc t tt i r ci cr
  have c3 : (ι c) ^ 3 = 1 := by rw [← map_pow, cc, map_one]
  have r3 (z : point (1 : K)) : r (r (r z)) = z := by
    apply coordsInj
    change coords (r^[3] z) = _; rw [rotN _ _ cr, c3]; cases z <;> simp [coords]
  constructor
  · intro cond
    have rId (z : point (1 : K)) : r^[n] z = z := by
      rcases cond with h | dv
      · apply coordsInj; rw [rotN _ _ cr, h, map_one]; cases z <;> simp [coords]
      · rw [repeat3 _ r3, Nat.mod_eq_zero_of_dvd dv]; rfl
    exact scalar m i inj (fun z => (rg z).trans (by rw [rId])) (T _ odds.2).choose
  · intro nc dv; obtain ⟨e, rotates⟩ := T _ odds.1
    have trace :=
      cubicTrace _ c3 (fun h => nc (ι.injective (h.trans ι.map_one.symm))) r cr
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h
    · exact
        cyclic m i inj r r3 trace true
          (fun z => (rg z).trans (by rw [repeat3 _ r3, h]; rfl)) e (rotates nc)
    · exact
        cyclic m i inj r r3 trace false
          (fun z => (rg z).trans (by rw [repeat3 _ r3, h]; rfl)) e (rotates nc)

private abbrev yEq {k : Type*} [Field k] (c : k) (xy : k × k) :=
  xy.2 ^ 2 + xy.2 = c * xy.1 ^ 3

private lemma fourCount {k : Type*} [Field k] [Fintype k] [CharP k 2] [DecidableEq k]
    (size : Fintype.card k = 4) (c : k) (cc : c ^ 3 = 1) :
    Nat.card (point c) = if c = 1 then 9 else 3 := by
  classical
  have nz : c ≠ 0 := by intro h; rw [h] at cc; simp at cc
  have ch : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have el : (model c).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    simp [Δ, b₂, b₄, b₆, b₈, ch, show (27 : k) = 1 from by linear_combination 13 * ch, nz]
  have cube (x : k) (hx : x ≠ 0) : x ^ 3 = 1 := by
    simpa only [size] using FiniteField.pow_card_sub_one_eq_one x hx
  have z0 (y : k) : y ^ 2 + y = 0 ↔ y = 0 ∨ y = 1 := by
    rw [show y ^ 2 + y = y * (y - 1) from by linear_combination y * ch, mul_eq_zero,
      sub_eq_zero]
  have values (y : k) : y ^ 2 + y = 0 ∨ y ^ 2 + y = 1 := by
    have four : y ^ 4 = y := by simpa only [size] using FiniteField.pow_card y
    apply
      (mul_eq_zero.mp
            (show (y ^ 2 + y) * (y ^ 2 + y - 1) = 0 from by
              linear_combination four + y ^ 3 * ch)).imp_right
        sub_eq_zero.mp
  let sol (x : k) := Finset.univ.filter (fun y : k => y ^ 2 + y = c * x ^ 3)
  have zz : sol 0 = {0, 1} := by ext y; simp [sol, z0]
  have each (x : k) (hx : x ≠ 0) : sol x = if c = 1 then (Finset.univ \ {0, 1}) else ∅ := by
    ext y
    rw [show sol x = Finset.univ.filter (fun y : k => y ^ 2 + y = c) by
        simp [sol, cube x hx]]
    by_cases hc : c = 1
    · rw [ite_eq_left hc, hc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h e; have q := (z0 y).mpr e; rw [h] at q; exact one_ne_zero q
      · intro h; exact (values y).resolve_left (fun eq => h ((z0 y).mp eq))
    · rw [ite_eq_right hc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro e; rcases values y with h | h
      · exact nz (e.symm.trans h)
      · exact hc (e.symm.trans h)
  have pairCard : Nat.card { xy : k × k // yEq c xy } = ∑ x : k, (sol x).card := by
    let e : { xy : k × k // yEq c xy } ≃ Σ x : k, ↥(sol x) :=
      {
        toFun := fun ⟨xy, h⟩ =>
          ⟨xy.1, ⟨xy.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩,
        invFun := fun ⟨x, y⟩ => ⟨(x, y.val), (Finset.mem_filter.mp y.prop).2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]; simp
  have cancel (z : k) : c * (z / c) = z := by field_simp
  let e : { xy : k × k // yEq c xy } ≃ { xy : k × k // (model c).Equation xy.1 xy.2 } :=
    { toFun := fun ⟨xy, h⟩ => ⟨(c * xy.1, c * xy.2), (scale nz ..).mp h⟩,
      invFun := fun ⟨xy, h⟩ =>
        ⟨(xy.1 / c, xy.2 / c), (scale nz ..).mpr (by simpa only [cancel] using h)⟩,
      left_inv := by rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext; simp [nz],
      right_inv := by
        rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext
        exact Prod.ext (cancel x) (cancel y) }
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one, ← Nat.card_congr e,
    pairCard, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : k)), zz]
  have c2 : ({0, 1} : Finset k).card = 2 := by simp
  have cother : (Finset.univ \ ({0, 1} : Finset k)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, size, c2]
  have sum :=
    Finset.sum_congr (s₁ := Finset.univ.erase (0 : k)) rfl
      (fun x hx => congrArg Finset.card (each x (Finset.mem_erase.mp hx).1))
  rw [c2, sum]; split_ifs <;> simp [cother, Finset.card_erase_of_mem, size]

/-- **Point groups of the three cubic twists over the four-element field.**
Over the field with four elements take $y^2+y=cx^3$, where $c$ is one of the three
cube roots of unity. The change $(X,Y)=(cx,cy)$ gives $Y^2+cY=X^3$. Direct counting
gives nine points for $c=1$ and three for each of the other choices. In the usual
elliptic zeta formula the respective numerators are $1+4T+4T^2$ and $1-2T+4T^2$.

In extension degree $n>0$ put $m=(-2)^n$. If the twist is trivial or three divides $n$,
the group is the product of two cyclic groups of order $|m-1|$. Otherwise it is cyclic
of order $4^n+1+m$. For either nontrivial twist the first three groups are thus cyclic
of orders three and twenty-one, then the product of two cyclic groups of order nine.

Use the following finite-field and torsion inputs. Embed the field of $4^n$ elements in
an algebraic closure as the fixed field of the $4^n$-power map. Use the point
homomorphisms from the twist isomorphism and cubic rotation: for $t^3=c$ the former
in normalized coordinates is $(X,Y)\mapsto(tX/c,Y/c)$, and the latter multiplies the
untwisted abscissa by $c$. Use the prime-to-two torsion description: at odd level $d$
the geometric torsion is a pair of cyclic groups of order $d$, with a basis for the
nontrivial cubic rotation coming from the Eisenstein integers, in which it sends
$(a,b)$ to $(-b,a-b)$. The rationality condition and the group structure are deduced,
not assumed. On the untwisted cubic the fourth-power map equals multiplication by
minus two. For a nontrivial rotation the fixed-point equations determine one coordinate
from the other with coefficient one, which gives cyclicity even at three.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf),
second edition, IV, Exercise 11.6(a,b), p. 173, and §9, Theorem 9.10, pp. 155–157.
The cubic-twist groups over all finite extensions are deductions. -/
public theorem binary_cubic_twist_point_groups_over_extensions :
    let W (k : Type) [Field k] (c : k) : WeierstrassCurve k := ⟨0, 0, c, 0, 0⟩
    let pt {k : Type} [Field k] [DecidableEq k] (c : k) := (W k c).toAffine.Point
    let coord {k : Type} [Field k] [DecidableEq k] {c : k} (P : pt c) : Option (k × k) :=
      match P with
      | .zero => none
      | .some x y _ => Option.some (x, y)
    let tor (G : Type) [AddCommGroup G] (d : ℕ) : AddSubgroup G :=
      ((d : ℤ) • AddMonoidHom.id G).ker
    (∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] [CharP k 2],
        Fintype.card k = 4 →
          ∀ c : k,
            c ^ 3 = 1 →
              let N := Nat.card (pt c)
              let X : Polynomial ℤ := Polynomial.X
              (∀ x y : k,
                  y ^ 2 + y = c * x ^ 3 ↔ (W k c).toAffine.Equation (c * x) (c * y)) ∧
                N = (if c = 1 then 9 else 3) ∧
                  (1 + Polynomial.C ((N : ℤ) - 5) * X + 4 * X ^ 2) =
                    (if c = 1 then 1 + 4 * X + 4 * X ^ 2 else 1 - 2 * X + 4 * X ^ 2)) ∧
      (∀ (k K : Type) [Field k] [Field K] [CharP k 2] [CharP K 2] [DecidableEq k]
          [DecidableEq K] (ι : k →+* K) (n : ℕ),
          0 < n →
            (∀ z : K, z ^ (4 ^ n) = z ↔ z ∈ Set.range ι) →
              ∀ (c : k) (t : K),
                c ^ 3 = 1 →
                  t ^ 3 = ι c →
                    ∀ (i : pt c →+ pt (1 : K)) (r : pt (1 : K) →+ pt (1 : K)),
                      (∀ z,
                          coord (i z) =
                            (coord z).map (fun q => (t * ι q.1 / (ι c), ι q.2 / (ι c)))) →
                        (∀ z, coord (r z) = (coord z).map (fun q => (ι c * q.1, q.2))) →
                          (∀ d : ℕ,
                              Odd d →
                                ∃ e : tor (pt (1 : K)) d ≃+ ZMod d × ZMod d,
                                  c ≠ 1 →
                                    ∀ a : tor (pt (1 : K)) d,
                                      ∀ h : r a.val ∈ tor (pt (1 : K)) d,
                                        e ⟨r a.val, h⟩ = (-(e a).2, (e a).1 - (e a).2)) →
                            let m := (-2 : ℤ) ^ n
                            (∀ z : pt (1 : K),
                                coord (m • z) =
                                  (coord z).map
                                    (fun q => (q.1 ^ (4 ^ n), q.2 ^ (4 ^ n)))) ∧
                              (∀ z : pt (1 : K), z ∈ i.range ↔ m • z = r^[n] z) ∧
                                (c = 1 ∨ 3 ∣ n →
                                    Nonempty
                                      (pt c ≃+
                                        ZMod (m - 1).natAbs × ZMod (m - 1).natAbs)) ∧
                                  (c ≠ 1 →
                                    ¬3 ∣ n →
                                      Nonempty
                                        (pt c ≃+ ZMod ((4 : ℤ) ^ n + 1 + m).natAbs))) ∧
        (∀ (m : ℤ) (p : ℕ),
            p.Prime →
              ¬((p : ℤ) ∣ -1 ∧ (p : ℤ) ∣ m) ∧ ¬((p : ℤ) ∣ -1 - m ∧ (p : ℤ) ∣ -m)) ∧
          (((4 : ℤ) ^ 1 + 1 + (-2) ^ 1).natAbs = 3 ∧
            ((4 : ℤ) ^ 2 + 1 + (-2) ^ 2).natAbs = 21 ∧ (((-2 : ℤ) ^ 3) - 1).natAbs = 9) := by
  intro W pt coord tor; refine ⟨?_, ?_, ?_, by decide⟩
  · intro k _ _ _ _ card c cc N X; have cn : c ≠ 0 := by intro e; rw [e] at cc; simp at cc
    have n : N = if c = 1 then 9 else 3 := fourCount card c cc; refine ⟨scale cn, n, ?_⟩
    rw [n]; split_ifs <;> norm_num [Polynomial.C_ofNat]; ring
  · intro k K _ _ _ _ _ _ ι n hn base c t cc tt i r ci cr T m
    have co {F : Type} [Field F] [DecidableEq F] {v : F} (z : pt v) :
      coord z = coords z := by cases z <;> rfl
    simp only [co] at ci cr ⊢; have h := groupLaw ι n hn base c cc t tt i r ci cr T
    obtain ⟨_, fix⟩ := twistDescent ι n base c cc t tt i r ci cr
    have pow : m ^ 2 = (4 : ℤ) ^ n := by
      change ((-2 : ℤ) ^ n) ^ 2 = 4 ^ n
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact
      ⟨coordsFn n, fix, h.1, fun ne rem => by
        have iso := h.2 ne rem
        change Nonempty (pt c ≃+ ZMod (m ^ 2 + m + 1).natAbs) at iso
        rwa [pow, add_right_comm] at iso⟩
  · intro m p prime
    have nd : ¬(p : ℤ) ∣ -1 := by
      simpa using (show ¬(p : ℤ) ∣ 1 by exact_mod_cast prime.not_dvd_one)
    refine ⟨fun h => nd h.1, fun h => nd ?_⟩; convert dvd_sub h.1 h.2 using 1; ring


end WeierstrassCurve
