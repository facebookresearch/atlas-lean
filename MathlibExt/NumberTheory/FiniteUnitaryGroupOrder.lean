/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Order of the finite unitary group

Split a Hermitian space at a unit vector. Counting the possible first vectors and then
the isometries between their orthogonal complements gives the order in every characteristic.
-/

namespace MetaMathlibExt
namespace UnitaryOrder
universe u v
variable {F : Type u} [Field F] [Finite F] {q : ℕ}

private theorem qadd (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (x y : F) :
    (x + y) ^ q = x ^ q + y ^ q := by
  let := Fintype.ofFinite F
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨r, hr⟩ := CharP.exists F
  obtain ⟨n, hrp, hc⟩ := FiniteField.card F r
  have hd : p ∣ r ^ (n : ℕ) := by
    rw [← hc, Fintype.card_eq_nat_card, hF]
    exact dvd_pow (dvd_pow_self p (by omega : k ≠ 0)) (by decide : 2 ≠ 0)
  have e := (Nat.dvd_prime hrp).mp (hp.dvd_of_dvd_pow hd)
  rcases e with e|e
  · exact (hp.ne_one e).elim
  · subst r
    let : Fact p.Prime := ⟨hp⟩
    exact add_pow_char_pow x y p k

private theorem qq (hF : Nat.card F = q ^ 2) (x : F) : (x ^ q) ^ q = x := by
  let := Fintype.ofFinite F
  rw [← pow_mul, ← sq, ← hF, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private theorem sizeFactor (hq : 1 < q) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  exact Nat.sub_eq_of_eq_add (by ring)

-- On the cyclic group of units the norm image is exactly the Frobenius-fixed subgroup.
private theorem norm_range (hq : 1 < q) (hF : Nat.card F = q ^ 2) :
    (powMonoidHom (q + 1) : Fˣ →* Fˣ).range = (powMonoidHom (q - 1) : Fˣ →* Fˣ).ker := by
  have hc : Nat.card Fˣ = (q - 1) * (q + 1) := by rw [Nat.card_units, hF, sizeFactor hq]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x, rfl⟩
    change (x ^ (q + 1)) ^ (q - 1) = 1
    rw [← pow_mul, mul_comm, ← hc, pow_card_eq_one']
  · rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range, hc,
      Nat.gcd_eq_right (dvd_mul_right ..), Nat.gcd_eq_right (dvd_mul_left ..),
      Nat.mul_div_cancel _ (by omega)]

private theorem norm_exists (hq : 1 < q) (hF : Nat.card F = q ^ 2) {b : F}
    (hb : b ^ q = b) (hne : b ≠ 0) : ∃ a : F, a ^ (q + 1) = b := by
  let u := Units.mk0 b hne
  have hu : u ^ q = u := Units.ext (by simpa [u] using hb)
  have hu' : u ∈ (powMonoidHom (q - 1) : Fˣ →* Fˣ).ker := by
    change u ^ (q - 1) = 1
    apply mul_right_cancel (b := u)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hu]
  rw [← norm_range hq hF] at hu'
  obtain ⟨a, ha⟩ := hu'
  exact ⟨a, congrArg Units.val ha⟩

private theorem nonfixed (hq : 1 < q) (hF : Nat.card F = q ^ 2) : ∃ a : F, a ^ q ≠ a := by
  by_contra! hall
  have he : (powMonoidHom (q - 1) : Fˣ →* Fˣ).ker = ⊤ := by
    apply top_unique; intro u _
    change u ^ (q - 1) = 1
    apply mul_right_cancel (b := u)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact Units.ext (hall u)
  have hc := IsCyclic.card_powMonoidHom_ker Fˣ (q - 1)
  rw [he, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_units, hF, sizeFactor hq,
    Nat.gcd_eq_right (dvd_mul_right ..)] at hc
  have hp : 0 < q - 1 := by omega
  nlinarith

private theorem normFiber_one (hq : 1 < q) (hF : Nat.card F = q ^ 2) :
    Nat.card {x : F // x ^ (q + 1) = 1} = q + 1 := by
  let e : {x : F // x ^ (q + 1) = 1} ≃ (powMonoidHom (q + 1) : Fˣ →* Fˣ).ker :=
    { toFun x := ⟨Units.mk0 x.1 (by rintro he; simpa [he] using x.2), Units.ext x.2⟩
      invFun x := ⟨x.1, congrArg Units.val x.2⟩
      left_inv _ := rfl
      right_inv _ := Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_units, hF, sizeFactor hq,
    Nat.gcd_eq_right (dvd_mul_left ..)]

open scoped Classical in
private theorem normFiber (hq : 1 < q) (hF : Nat.card F = q ^ 2) (b : F) (hb : b ^ q = b) :
    Nat.card {x : F // x ^ (q + 1) = b} = if b = 0 then 1 else q + 1 := by
  classical
  split_ifs with h
  · subst b
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨⟨0, by simp⟩, fun x ↦ Subtype.ext (by simpa using x.2)⟩
  · obtain ⟨a, ha⟩ := norm_exists hq hF hb h
    have hna : a ≠ 0 := by rintro rfl; simp at ha; exact h ha.symm
    let e : {x : F // x ^ (q + 1) = 1} ≃ {x : F // x ^ (q + 1) = b} :=
      { toFun x := ⟨a * x.1, by rw [mul_pow, ha, x.2, mul_one]⟩
        invFun x := ⟨x.1/a, by rw [div_pow, ha, x.2, div_self h]⟩
        left_inv x := Subtype.ext (by field_simp)
        right_inv x := Subtype.ext (by field_simp) }
    rw [← Nat.card_congr e, normFiber_one hq hF]

variable {W : Type v} [AddCommGroup W] [Module F W]

private structure Form (q : ℕ) (F W : Type*) [Field F] [AddCommGroup W] [Module F W] where
  val : W →ₗ[F] (W → F)
  herm : ∀ x y, val y x = val x y ^ q
  nondeg : ∀ x, (∀ y, val x y = 0) → x = 0

private abbrev Form.UnitVec (h : Form q F W) := {x : W // h.val x x = 1}

private def Form.eval (h : Form q F W) (v : W) : W →ₗ[F] F :=
  (LinearMap.proj v).comp h.val

private theorem Form.right_add (h : Form q F W) (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2)
    (x y z : W) : h.val x (y + z) = h.val x y + h.val x z := by
  rw [h.herm (y + z) x, h.herm y x, h.herm z x]
  simp [qadd hq hF]

omit [Finite F] in
private theorem Form.right_smul (h : Form q F W) (x y : W) (a : F) :
    h.val x (a • y) = a ^ q * h.val x y := by
  rw [h.herm (a • y) x, h.herm y x]; simp [mul_pow]

-- Polarization with a non-fixed scalar also works in characteristic two.
private theorem Form.exists_unit (h : Form q F W) (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2)
    [Nontrivial W] : Nonempty h.UnitVec := by
  have hn : ∃ x, h.val x x ≠ 0 := by
    by_contra! hz
    have cross (x y : W) : h.val x y + h.val y x = 0 := by
      have := hz (x + y)
      simpa [h.right_add hq hF, hz, add_comm] using this
    obtain ⟨a, ha⟩ := nonfixed hq.one_lt hF
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    apply hx; apply h.nondeg; intro y
    have e := cross (a • x) y
    rw [h.right_smul] at e
    have e' : a * h.val x y + a ^ q * h.val y x = 0 := by simpa using e
    have ez : (a ^ q - a) * h.val x y = 0 := by linear_combination a ^ q * cross x y - e'
    exact (mul_eq_zero.mp ez).resolve_left (sub_ne_zero.mpr ha)
  obtain ⟨v, hv⟩ := hn
  have hinv : (h.val v v)⁻¹ ^ q = (h.val v v)⁻¹ := by rw [inv_pow, ← h.herm v v]
  obtain ⟨a, ha⟩ := norm_exists hq.one_lt hF hinv (inv_ne_zero hv)
  refine ⟨⟨a • v, ?_⟩⟩
  rw [h.right_smul, map_smul]; change a ^ q * (a * h.val v v) = 1
  rw [← mul_assoc, ← pow_succ, ha, inv_mul_cancel₀ hv]

private abbrev Form.Perp (h : Form q F W) (v : h.UnitVec) := (h.eval v.val).ker

private def Form.split (h : Form q F W) (v : h.UnitVec) : (F × h.Perp v) ≃ₗ[F] W where
  toFun z := z.1 • v.val + z.2.val
  invFun x := (h.val x v.val, ⟨x - h.val x v.val • v.val, by
    change h.val (x - h.val x v.val • v.val) v.val = 0
    simp [v.property]⟩)
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add, smul_smul]
  left_inv := by
    rintro ⟨a, x⟩
    have hx : h.val x.val v.val = 0 := x.property
    ext <;> simp [v.property, hx]
  right_inv x := by simp

private theorem Form.split_pair (h : Form q F W) (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2)
    (v : h.UnitVec) (x y : F × h.Perp v) :
    h.val (h.split v x) (h.split v y) = x.1 * y.1 ^ q + h.val x.2.val y.2.val := by
  have hx : h.val x.2.val v.val = 0 := x.2.property
  have hy : h.val v.val y.2.val = 0 := by
    rw [h.herm, show h.val y.2.val v.val = 0 from y.2.property, zero_pow hq.ne_zero]
  change h.val (x.1 • v.val + x.2.val) (y.1 • v.val + y.2.val) = _
  simp [h.right_add hq hF, h.right_smul, v.property, hx, hy, mul_comm]

private def Form.restrict (h : Form q F W) (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2)
    (v : h.UnitVec) : Form q F (h.Perp v) where
  val := { toFun x y := h.val x.val y.val
           map_add' x y := by ext; simp
           map_smul' a x := by ext; simp }
  herm x y := h.herm x.val y.val
  nondeg x hx := by
    apply Subtype.ext; apply h.nondeg; intro y
    obtain ⟨⟨a, z⟩, rfl⟩ := (h.split v).surjective y
    change h.val x.val (a • v.val + z.val) = 0
    rw [h.right_add hq hF, h.right_smul, show h.val x.val v.val = 0 from x.property,
      show h.val x.val z.val = 0 from hx z, mul_zero, add_zero]

omit [Finite F] in
private theorem Form.dim_perp (h : Form q F W) [FiniteDimensional F W] (v : h.UnitVec) :
    1 + Module.finrank F (h.Perp v) = Module.finrank F W := by
  simpa [Module.finrank_prod] using (h.split v).finrank_eq

private def Form.unitSplit (h : Form q F W) (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2)
    (v : h.UnitVec) :
    ((z : h.Perp v) × {a : F // a ^ (q + 1) = 1 - h.val z.val z.val}) ≃ h.UnitVec where
  toFun p := ⟨h.split v (p.2.val, p.1), by
    rw [h.split_pair hq hF]; change p.2.val * p.2.val ^ q + h.val p.1.val p.1.val = 1
    rw [mul_comm, ← pow_succ, p.2.property, sub_add_cancel]⟩
  invFun x :=
    let z := (h.split v).symm x.val
    ⟨z.2, ⟨z.1, by
      have e := h.split_pair hq hF v z z
      rw [show h.split v z = x.val from (h.split v).apply_symm_apply _, x.property] at e
      rw [pow_succ, mul_comm]; exact eq_sub_of_add_eq e.symm⟩⟩
  left_inv := by
    rintro ⟨z, ⟨a, ha⟩⟩
    apply Sigma.ext ((congrArg Prod.snd ((h.split v).symm_apply_apply (a, z))))
    exact Subtype.heq_iff_coe_eq (by simp) |>.mpr
      (congrArg Prod.fst ((h.split v).symm_apply_apply (a, z)))
  right_inv := by intro x; exact Subtype.ext ((h.split v).apply_symm_apply _)

-- Split off one scalar. Nonzero norm fibers have size q+1; the zero fiber has size one.
private theorem Form.unit_rec (h : Form q F W) [FiniteDimensional F W] (hq : IsPrimePow q)
    (hF : Nat.card F = q ^ 2) (v : h.UnitVec) :
    (Nat.card h.UnitVec : ℤ) = (q + 1 : ℤ) * ((q : ℤ) ^ 2) ^ (Module.finrank F (h.Perp v)) -
      (q : ℤ) * Nat.card (h.restrict hq hF v).UnitVec := by
  classical
  let : Finite W := Finite.of_injective _ (Module.finBasis F W).equivFun.injective
  let := Fintype.ofFinite (h.Perp v)
  have nf (z : h.Perp v) : (1 - h.val z.val z.val) ^ q = 1 - h.val z.val z.val := by
    apply add_right_cancel (b := h.val z.val z.val)
    conv_lhs => rhs; rw [h.herm z.val z.val]
    rw [← qadd hq hF, sub_add_cancel, one_pow]
  have hcard := (Nat.card_congr (h.unitSplit hq hF v)).symm
  rw [Nat.card_sigma] at hcard
  simp_rw [fun z : h.Perp v ↦ normFiber hq.one_lt hF _ (nf z), sub_eq_zero,
    eq_comm (a := (1 : F))] at hcard
  let s := Finset.univ.filter fun z : h.Perp v ↦ h.val z.val z.val = 1
  have hs : s.card = Nat.card (h.restrict hq hF v).UnitVec := by
    change _ = Nat.card {z : h.Perp v // h.val z.val z.val = 1}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs' : sᶜ.card + s.card = Fintype.card (h.Perp v) := Finset.card_compl_add_card s
  have ht := Module.natCard_eq_pow_finrank (K := F) (V := h.Perp v)
  rw [Nat.card_eq_fintype_card, hF] at ht
  have hu : Nat.card h.UnitVec = s.card + sᶜ.card * (q + 1) := by
    rw [hcard, Finset.sum_ite]; simp [s, Finset.compl_filter]
  zify at hs hs' ht hu ⊢
  linear_combination hu + (q + 1 : ℤ) * hs' + (q + 1 : ℤ) * ht - (q : ℤ) * hs

private theorem Form.unit_count (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (n : ℕ)
    {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W] (h : Form q F W)
    (hd : Module.finrank F W = n) :
    (Nat.card h.UnitVec : ℤ) = (q : ℤ) ^ (n - 1) * ((q : ℤ) ^ n - (-1) ^ n) := by
  induction n generalizing W with
  | zero =>
    have := (Module.finrank_zero_iff.mp hd)
    have no : IsEmpty h.UnitVec := ⟨fun x ↦ by
      have hz := Subsingleton.elim x.val 0
      have := x.property
      simp [hz] at this⟩
    simp
  | succ n ih =>
    have : Nontrivial W := not_subsingleton_iff_nontrivial.mp (fun hs ↦ by
      have : Module.finrank F W = 0 := Module.finrank_zero_iff.mpr hs; omega)
    obtain ⟨v⟩ := h.exists_unit hq hF
    have hp := h.dim_perp v
    have hp' : Module.finrank F (h.Perp v) = n := by omega
    rw [h.unit_rec hq hF v, hp', ih (h.restrict hq hF v) hp']
    cases n with
    | zero => simp
    | succ k => simp [pow_succ, mul_pow]; ring

private abbrev Form.Iso {Z : Type*} [AddCommGroup Z] [Module F Z]
    (h : Form q F W) (t : Form q F Z) :=
  {g : W ≃ₗ[F] Z // ∀ x y, t.val (g x) (g y) = h.val x y}

variable {Z : Type v} [AddCommGroup Z] [Module F Z]

private def Form.extend (h : Form q F W) (t : Form q F Z)
    (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (v : h.UnitVec) (w : t.UnitVec)
    (e : (h.restrict hq hF v).Iso (t.restrict hq hF w)) : h.Iso t :=
  ⟨((h.split v).symm.trans ((LinearEquiv.refl F F).prodCongr e.val)).trans (t.split w), by
    intro x y
    obtain ⟨x, rfl⟩ := (h.split v).surjective x
    obtain ⟨y, rfl⟩ := (h.split v).surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, t.split_pair hq hF, h.split_pair hq hF]
    exact congrArg (x.1 * y.1 ^ q + ·) (e.property x.2 y.2)⟩

private def Form.imageUnit (h : Form q F W) (t : Form q F Z) (g : h.Iso t) (v : h.UnitVec) :
    t.UnitVec := ⟨g.val v.val, (g.property _ _).trans v.property⟩

private noncomputable def Form.onPerp (h : Form q F W) (t : Form q F Z) (hq : IsPrimePow q)
    (hF : Nat.card F = q ^ 2) (v : h.UnitVec) (g : h.Iso t) :
    (h.restrict hq hF v).Iso (t.restrict hq hF (h.imageUnit t g v)) := by
  let w := h.imageUnit t g v
  let f : h.Perp v →ₗ[F] t.Perp w :=
    (g.val.toLinearMap.domRestrict _).codRestrict _ fun x ↦
      (g.property x.val v.val).trans x.property
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y e ↦
    Subtype.ext (g.val.injective (congrArg Subtype.val e)), ?_⟩,
    fun x y ↦ g.property x.val y.val⟩
  intro z
  obtain ⟨x, hx⟩ := g.val.surjective z.val
  have hx' : h.val x v.val = 0 := by rw [← g.property, hx]; exact z.property
  exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩

private theorem Form.extend_apply (h : Form q F W) (t : Form q F Z)
    (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (v : h.UnitVec) (w : t.UnitVec)
    (e : (h.restrict hq hF v).Iso (t.restrict hq hF w)) (a : F) (z : h.Perp v) :
    (h.extend t hq hF v w e).val (a • v.val + z.val) = a • w.val + (e.val z).val := by
  change t.split w (((LinearEquiv.refl F F).prodCongr e.val)
    ((h.split v).symm (h.split v (a, z)))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

private theorem Form.extend_vertex (h : Form q F W) (t : Form q F Z)
    (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (v : h.UnitVec) (w : t.UnitVec)
    (e : (h.restrict hq hF v).Iso (t.restrict hq hF w)) :
    h.imageUnit t (h.extend t hq hF v w e) v = w := by
  apply Subtype.ext; simpa [Form.imageUnit] using h.extend_apply t hq hF v w e 1 0

-- An isometry sending v to w is uniquely determined by an isometry of their complements.
private noncomputable def Form.isoFiber (h : Form q F W) (t : Form q F Z)
    (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (v : h.UnitVec) (w : t.UnitVec) :
    (h.restrict hq hF v).Iso (t.restrict hq hF w) ≃ {g : h.Iso t // h.imageUnit t g v = w} := by
  apply Equiv.ofBijective (fun e ↦ ⟨h.extend t hq hF v w e, h.extend_vertex t hq hF v w e⟩)
  constructor
  · intro e f eq
    apply Subtype.ext; apply LinearEquiv.ext; intro z; apply Subtype.ext
    have eq' := congrArg (fun (p : {g : h.Iso t // h.imageUnit t g v = w}) ↦
      p.val.val ((0 : F) • v.val + z.val)) eq
    change (h.extend t hq hF v w e).val ((0 : F) • v.val + z.val) =
      (h.extend t hq hF v w f).val ((0 : F) • v.val + z.val) at eq'
    simpa only [zero_smul, zero_add] using
      ((h.extend_apply t hq hF v w e 0 z).symm.trans (eq'.trans (h.extend_apply t hq hF v w f 0 z)))
  · rintro ⟨g, rfl⟩
    refine ⟨h.onPerp t hq hF v g, ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro y
    obtain ⟨⟨a, z⟩, rfl⟩ := (h.split v).surjective y
    change (h.extend t hq hF v _ _).val (a • v.val + z.val) = g.val (a • v.val + z.val)
    rw [h.extend_apply, map_add, map_smul]; rfl

private def orders (q : ℤ) (n : ℕ) : ℤ :=
  ∏ j ∈ Finset.range n, q ^ j * (q ^ (j + 1) - (-1) ^ (j + 1))

private theorem Form.iso_count (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (n : ℕ)
    {W Z : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] (h : Form q F W) (t : Form q F Z)
    (hd : Module.finrank F W = n) (td : Module.finrank F Z = n) :
    (Nat.card (h.Iso t) : ℤ) = orders q n := by
  induction n generalizing W Z with
  | zero =>
    have sw := Module.finrank_zero_iff.mp hd
    have sz := Module.finrank_zero_iff.mp td
    have es : Subsingleton (h.Iso t) :=
      ⟨fun a b ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)⟩
    have ne : Nonempty (h.Iso t) := ⟨⟨LinearEquiv.ofSubsingleton W Z, by
      intro x y; rw [Subsingleton.elim x 0]; simp⟩⟩
    simp [Nat.card_unique, orders]
  | succ n ih =>
    classical
    have : Nontrivial W := not_subsingleton_iff_nontrivial.mp (fun hs ↦ by
      have : Module.finrank F W = 0 := Module.finrank_zero_iff.mpr hs; omega)
    obtain ⟨v⟩ := h.exists_unit hq hF
    have : Finite W := Finite.of_injective _ (Module.finBasis F W).equivFun.injective
    have : Finite Z := Finite.of_injective _ (Module.finBasis F Z).equivFun.injective
    have : Finite (W ≃ₗ[F] Z) := Finite.of_injective (fun e : W ≃ₗ[F] Z ↦ (e : W → Z))
      (fun _ _ eq ↦ LinearEquiv.ext (congrFun eq))
    let := Fintype.ofFinite t.UnitVec
    have r (w : t.UnitVec) :
        (Nat.card {g : h.Iso t // h.imageUnit t g v = w} : ℤ) = orders q n := by
      rw [← Nat.card_congr (h.isoFiber t hq hF v w)]
      have dv := h.dim_perp v; have dw := t.dim_perp w
      exact ih (h.restrict hq hF v) (t.restrict hq hF w) (by omega) (by omega)
    have fibers :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv (fun g : h.Iso t ↦ h.imageUnit t g v))).symm
    rw [Nat.card_sigma] at fibers
    rw [fibers, Nat.cast_sum]; simp_rw [r]; simp only [Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_eq_nat_card, t.unit_count hq hF _ td, Nat.add_sub_cancel]
    simp only [orders, Finset.prod_range_succ]; ring

private theorem orders_closed (Q : ℤ) (n : ℕ) : orders Q n =
    Q ^ (n * (n - 1)/2) * ∏ j ∈ Finset.Icc 1 n, (Q ^ j - (-1) ^ j) := by
  rw [orders, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]

private theorem orders_rat (Q : ℤ) (hQ : Q ≠ 0) (n : ℕ) : (orders Q n : ℚ) =
    (Q : ℚ) ^ (n ^ 2) * ∏ j ∈ Finset.Icc 1 n, (1 - (-(Q : ℚ)) ^ (-(j : ℤ))) := by
  have hn : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ
  have step (j : ℕ) : (Q : ℚ) ^ j - (-1) ^ j =
      (Q : ℚ) ^ j * (1 - (-(Q : ℚ)) ^ (-(j : ℤ))) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, neg_pow (Q : ℚ)⁻¹, inv_pow]
    field_simp
  induction n with
  | zero => simp [orders]
  | succ n ih =>
    have hs : orders Q (n + 1) = orders Q n * (Q ^ n * (Q ^ (n + 1) - (-1) ^ (n + 1))) :=
      Finset.prod_range_succ ..
    rw [hs]; push_cast; rw [ih, step (n + 1), Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      show (n + 1) ^ 2 = n ^ 2 + n + (n + 1) by ring, pow_add, pow_add]; ring

end UnitaryOrder

universe u v

/-- Let `F` be a field of order `q²` for a prime power `q`, with involution `a ↦ a ^ q`.
Let `h` be a nondegenerate Hermitian form on an `F`-vector space `W` of dimension `m ≥ 1`,
linear in its first argument. If `n` is the number of `F`-linear automorphisms of `W`
preserving `h`, then $n = q^{m(m-1)/2}\prod_{j=1}^m(q^j - (-1)^j)$ and
$q^{-m^2} n = \prod_{j=1}^m(1 - (-q)^{-j})$.

Source: M. Kirschmer, *Definite quadratic and hermitian forms with small class number*,
Habilitationsschrift (2016), Section 4.2, p. 53, the table after Lemma 4.2.5. -/
public theorem card_finiteUnitaryGroup
    (q : ℕ) (hq : IsPrimePow q) {F : Type u} [Field F] [Finite F] (hF : Nat.card F = q ^ 2)
    {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (hm : 1 ≤ Module.finrank F W) (h : W →ₗ[F] (W → F))
    (hHermitian : ∀ x y : W, h y x = h x y ^ q)
    (hNondegenerate : ∀ x : W, (∀ y : W, h x y = 0) → x = 0) :
    let m := Module.finrank F W
    let n := Nat.card {g : W ≃ₗ[F] W // ∀ x y : W, h (g x) (g y) = h x y}
    (n : ℤ) = (q : ℤ) ^ (m * (m - 1) / 2) * ∏ j ∈ Finset.Icc 1 m, ((q : ℤ) ^ j - (-1) ^ j) ∧
      (q : ℚ) ^ (-((m : ℤ) ^ 2)) * (n : ℚ) =
        ∏ j ∈ Finset.Icc 1 m, (1 - (-(q : ℚ)) ^ (-(j : ℤ))) := by
  let b : UnitaryOrder.Form q F W := ⟨h, hHermitian, hNondegenerate⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank F W ≠ 0)
  change (Nat.card (b.Iso b) : ℤ) = _ ∧ _
  have count := UnitaryOrder.Form.iso_count hq hF k.succ b b hk hk
  rw [← hk] at count
  constructor
  · exact count.trans (UnitaryOrder.orders_closed _ _)
  · have hr : (Nat.card (b.Iso b) : ℚ) = (UnitaryOrder.orders q (Module.finrank F W) : ℚ) := by
      exact_mod_cast count
    change (q : ℚ) ^ (-((Module.finrank F W : ℤ)^2)) * (Nat.card (b.Iso b) : ℚ) = _
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hqr : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [hr, UnitaryOrder.orders_rat _ hqz, zpow_neg, ← Nat.cast_pow, zpow_natCast]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hqr), one_mul]


namespace UnitaryOrder

open Module Submodule

variable {q : ℕ} {F : Type u} [Field F] {W : Type v} [AddCommGroup W] [Module F W]

private def Form.Regular (h : Form q F W) (S : Submodule F W) : Prop :=
  ∀ x ∈ S, (∀ y ∈ S, h.val x y = 0) → x = 0

private abbrev Form.Planes (h : Form q F W) (k : ℕ) :=
  {S : Submodule F W // finrank F S = k ∧ h.Regular S}

private def Form.onPlane (h : Form q F W) {k : ℕ} (S : h.Planes k) : Form q F S.val where
  val := { toFun := fun x y => h.val x.val y.val
           map_add' := fun x y => by ext; simp
           map_smul' := fun c x => by ext; simp }
  herm := fun x y => h.herm x.val y.val
  nondeg := fun x hx => Subtype.ext (S.prop.2 x.val x.prop (fun y hy => hx ⟨y, hy⟩))

/-- Adjoin the distinguished unit line to a subspace of its perpendicular space. -/
private def Form.adjoin (h : Form q F W) (v : h.UnitVec) (B : Submodule F (h.Perp v)) :
    Submodule F W := ((⊤ : Submodule F F).prod B).map (h.split v).toLinearMap

private theorem Form.split_mem_adjoin (h : Form q F W) (v : h.UnitVec) (B : Submodule F (h.Perp v))
    (a : F) (z : h.Perp v) : h.split v (a,z) ∈ h.adjoin v B ↔ z ∈ B := by
  change h.split v (a,z) ∈ ((⊤ : Submodule F F).prod B).map (h.split v).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact and_iff_right (Submodule.mem_top : a ∈ (⊤ : Submodule F F))

private theorem Form.unit_mem_adjoin (h : Form q F W) (v : h.UnitVec) (B : Submodule F (h.Perp v)) :
    v.val ∈ h.adjoin v B := by
  have hv : h.split v (1,0) = v.val := by change (1 : F) • v.val + 0 = _; simp
  rw [← hv]; exact (h.split_mem_adjoin v B 1 0).mpr B.zero_mem

private theorem Form.dim_adjoin (h : Form q F W) [FiniteDimensional F W] (v : h.UnitVec)
    (B : Submodule F (h.Perp v)) : finrank F (h.adjoin v B) = finrank F B + 1 := by
  let e : (F × B) ≃ₗ[F] h.adjoin v B := {
    toFun := fun p => ⟨h.split v (p.1,p.2.val), (h.split_mem_adjoin ..).mpr p.2.prop⟩
    invFun := fun x => let p := (h.split v).symm x.val
                       (p.1, ⟨p.2, (h.split_mem_adjoin ..).mp (by
                         change h.split v ((h.split v).symm x.val) ∈ _
                         rw [LinearEquiv.apply_symm_apply]; exact x.prop)⟩)
    map_add' := fun x y => Subtype.ext (map_add (h.split v) (x.1,x.2.val) (y.1,y.2.val))
    map_smul' := fun c x => Subtype.ext (map_smul (h.split v) c (x.1,x.2.val))
    left_inv := fun x => by
      apply Prod.ext
      · change ((h.split v).symm ((h.split v) (x.1,x.2.val))).1 = x.1
        rw [LinearEquiv.symm_apply_apply]
      · apply Subtype.ext
        change ((h.split v).symm ((h.split v) (x.1,x.2.val))).2 = x.2.val
        rw [LinearEquiv.symm_apply_apply]
    right_inv := fun x => Subtype.ext ((h.split v).apply_symm_apply x.val) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

private theorem Form.adjoin_drop (h : Form q F W) (v : h.UnitVec) (S : Submodule F W)
    (hv : v.val ∈ S) : h.adjoin v (S.comap (h.Perp v).subtype) = S := by
  ext x; obtain ⟨⟨a,z⟩, rfl⟩ := (h.split v).surjective x
  rw [h.split_mem_adjoin]
  change z.val ∈ S ↔ a • v.val + z.val ∈ S
  exact (S.add_mem_iff_right (S.smul_mem a hv)).symm

private theorem Form.drop_adjoin (h : Form q F W) (v : h.UnitVec) (B : Submodule F (h.Perp v)) :
    (h.adjoin v B).comap (h.Perp v).subtype = B := by
  ext z
  have hz : h.split v (0,z) = z.val := by change (0 : F) • v.val + z.val = _; simp
  change z.val ∈ h.adjoin v B ↔ _
  rw [← hz]; exact h.split_mem_adjoin v B 0 z

variable [Finite F]

private theorem Form.adjoin_regular (h : Form q F W) (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2)
    (v : h.UnitVec) (B : Submodule F (h.Perp v)) :
    h.Regular (h.adjoin v B) ↔ (h.restrict hq hF v).Regular B := by
  constructor
  · intro hr z hz hzero
    have ha := (h.split_mem_adjoin v B 0 z).mpr hz
    have h₀ := hr _ ha (by
      intro y hy
      obtain ⟨⟨a,w⟩, rfl⟩ := (h.split v).surjective y
      rw [h.split_pair hq hF]
      have hzw := hzero w ((h.split_mem_adjoin v B a w).mp hy)
      change h.val z.val w.val = 0 at hzw
      simpa only [zero_mul, zero_add] using hzw)
    apply Subtype.ext; simpa [Form.split] using h₀
  · intro hr x hx hzero
    obtain ⟨⟨a,z⟩, rfl⟩ := (h.split v).surjective x
    have ha := hzero (h.split v (1,0)) ((h.split_mem_adjoin v B 1 0).mpr B.zero_mem)
    rw [h.split_pair hq hF] at ha
    have ha₀ : a = 0 := by
      simpa only [one_pow, mul_one, Submodule.coe_zero, h.herm 0 z.val, map_zero, Pi.zero_apply,
        zero_pow hq.ne_zero, add_zero] using ha
    subst a
    have hz := hr z ((h.split_mem_adjoin v B 0 z).mp hx) (fun w hw => by
      have hy := hzero (h.split v (0,w)) ((h.split_mem_adjoin v B 0 w).mpr hw)
      change h.val z.val w.val = 0
      simpa only [h.split_pair hq hF, zero_mul, zero_add] using hy)
    subst z; exact map_zero (h.split v)


private def Form.through [FiniteDimensional F W] (h : Form q F W) (hq : IsPrimePow q)
    (hF : Nat.card F = q ^ 2) (v : h.UnitVec) (k : ℕ) :
    (h.restrict hq hF v).Planes k ≃ {S : h.Planes (k + 1) // v.val ∈ S.val} where
  toFun B := ⟨⟨h.adjoin v B.val, (h.dim_adjoin v B.val).trans (congrArg (· + 1) B.prop.1),
    (h.adjoin_regular hq hF v B.val).mpr B.prop.2⟩, h.unit_mem_adjoin v B.val⟩
  invFun S := by
    let B := S.val.val.comap (h.Perp v).subtype
    have he : h.adjoin v B = S.val.val := h.adjoin_drop v S.val.val S.prop
    have hd := h.dim_adjoin v B
    rw [he, S.val.prop.1] at hd
    refine ⟨B, by omega, (h.adjoin_regular hq hF v B).mp ?_⟩
    rw [he]; exact S.val.prop.2
  left_inv B := Subtype.ext (h.drop_adjoin v B.val)
  right_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    change h.adjoin v (S.val.val.comap (h.Perp v).subtype) = S.val.val
    exact h.adjoin_drop v S.val.val S.prop

private def Form.incidence (h : Form q F W) (k : ℕ) :
    (Σ S : h.Planes k, (h.onPlane S).UnitVec) ≃ Σ v : h.UnitVec, {S : h.Planes k // v.val ∈ S.val}
    where
  toFun z := ⟨⟨z.2.val.val, z.2.prop⟩, z.1, z.2.val.prop⟩
  invFun z := ⟨z.2.val, ⟨z.1.val, z.2.prop⟩, z.1.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def stepFactor (q : ℤ) (j : ℕ) : ℤ := q ^ j * (q ^ (j + 1) - (-1) ^ (j + 1))

private theorem orders_step (Q : ℤ) (j : ℕ) : orders Q (j + 1) = orders Q j * stepFactor Q j :=
  Finset.prod_range_succ ..

private theorem orders_pos (Q : ℤ) (hQ : 1 < Q) (n : ℕ) : 0 < orders Q n := by
  refine Finset.prod_pos (fun j _ => mul_pos (pow_pos (by omega : 0 < Q) _) (sub_pos.mpr ?_))
  have h₁ : (-1 : ℤ) ^ (j + 1) ≤ 1 := (le_abs_self _).trans (by rw [abs_neg_one_pow])
  exact h₁.trans_lt (one_lt_pow₀ hQ (Nat.succ_ne_zero j))

/-- Count incidences of a nondegenerate plane and its first unit vector, in either order. -/
private theorem Form.incidence_card [FiniteDimensional F W] (h : Form q F W) (hq : IsPrimePow q)
    (hF : Nat.card F = q ^ 2) (k : ℕ) [Fintype h.UnitVec] :
    (Nat.card (h.Planes (k + 1)) : ℤ) * stepFactor q k =
      ∑ v : h.UnitVec, (Nat.card ((h.restrict hq hF v).Planes k) : ℤ) := by
  classical
  have : _root_.Finite W := Module.finite_of_finite F
  have : _root_.Finite (Submodule F W) := _root_.Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (h.Planes (k + 1))
  have finiteSub (v : h.UnitVec) : _root_.Finite (Submodule F (h.Perp v)) :=
    _root_.Finite.of_injective _ SetLike.coe_injective
  let e := (h.incidence (k + 1)).trans (Equiv.sigmaCongrRight fun v => (h.through hq hF v k).symm)
  have hc := congrArg (fun t : ℕ => (t : ℤ)) (Nat.card_congr e)
  simp only [Nat.card_sigma, Nat.cast_sum] at hc
  have left (S : h.Planes (k + 1)) : (Nat.card (h.onPlane S).UnitVec : ℤ) = stepFactor q k := by
    simpa only [stepFactor, Nat.add_one_sub_one] using
      Form.unit_count hq hF (k + 1) (h.onPlane S) S.prop.1
  simpa only [left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    using hc

private theorem Form.plane_count (hq : IsPrimePow q) (hF : Nat.card F = q ^ 2) (k d : ℕ)
    {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W] (h : Form q F W)
    (hd : finrank F W = k + d) :
    (Nat.card (h.Planes k) : ℤ) * orders q k * orders q d = orders q (k + d) := by
  induction k generalizing W with
  | zero =>
    have hc : Nat.card (h.Planes 0) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨⊥, finrank_bot F W, fun x hx _ => hx⟩, fun S => Subtype.ext ?_⟩
      exact Submodule.finrank_eq_zero.mp S.prop.1
    rw [hc]; simp [orders]
  | succ k ih =>
    classical
    have : _root_.Finite W := Module.finite_of_finite F
    let _ := Fintype.ofFinite h.UnitVec
    have hp (v : h.UnitVec) : finrank F (h.Perp v) = k + d := by have := h.dim_perp v; omega
    have hu : (Nat.card h.UnitVec : ℤ) = stepFactor q (k + d) := by
      have hn : finrank F W = k + d + 1 := by omega
      simpa only [stepFactor, Nat.add_one_sub_one] using Form.unit_count hq hF _ h hn
    calc
      _ = ((Nat.card (h.Planes (k + 1)) : ℤ) * stepFactor q k) * (orders q k * orders q d) := by
        rw [orders_step]; ring
      _ = ∑ v : h.UnitVec, (Nat.card ((h.restrict hq hF v).Planes k) : ℤ) * orders q k *
            orders q d := by rw [h.incidence_card hq hF k, Finset.sum_mul]; simp only [mul_assoc]
      _ = (Nat.card h.UnitVec : ℤ) * orders q (k + d) := by
        simp only [ih (h.restrict hq hF _) (hp _), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_eq_nat_card]
      _ = _ := by rw [hu, show k + 1 + d = (k + d) + 1 by omega, orders_step, mul_comm]

end UnitaryOrder

/-- **Nondegenerate subspaces of a finite Hermitian space.** Let $W$ have dimension $n$ over
$\mathbb F_{q^2}$, with a nondegenerate Hermitian form for the involution $a\mapsto a^q$.
For $0\le k\le n$, the number of $k$-subspaces on which the restricted form is nondegenerate is

$$\frac{U_n}{U_k U_{n-k}},\qquad U_j=q^{\binom j2}\prod_{i=1}^j(q^i-(-1)^i).$$

Here $U_j$ is the order of the unitary isometry group, not the similitude group. The empty
product is one, and the formula includes characteristic two.

Source: S. P. Glasby, A. C. Niemeyer and C. E. Praeger, *Random generation of direct sums of
finite non-degenerate subspaces*, Linear Algebra and its Applications 649 (2022), 408–432,
[DOI](https://doi.org/10.1016/j.laa.2022.05.016), read in
[arXiv:2111.02198v2](https://arxiv.org/pdf/2111.02198v2#page=12), §4, (4)–(5), p. 12, and
Proposition 4.1(a) and its proof, p. 13. They give the unitary group-order ratio for
$1\le k\le n-1$; the endpoints $k=0$ and $k=n$, including dimension zero, are proved here. -/
public theorem natCard_nondegenerate_hermitian_subspaces
    (q : ℕ) (hq : IsPrimePow q) {F : Type u} [Field F] [Finite F] (hF : Nat.card F = q ^ 2)
    {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W] (h : W →ₗ[F] (W → F))
    (hHermitian : ∀ x y : W, h y x = h x y ^ q)
    (hNondegenerate : ∀ x : W, (∀ y : W, h x y = 0) → x = 0)
    (k : ℕ) (hk : k ≤ Module.finrank F W) :
    let n := Module.finrank F W
    let U := fun j : ℕ => (q : ℤ) ^ (j * (j - 1) / 2) *
      ∏ i ∈ Finset.Icc 1 j, ((q : ℤ) ^ i - (-1) ^ i)
    (Nat.card {S : Submodule F W // Module.finrank F S = k ∧
      ∀ x ∈ S, (∀ y ∈ S, h x y = 0) → x = 0} : ℤ) = U n / (U k * U (n - k)) := by
  let b : UnitaryOrder.Form q F W := ⟨h, hHermitian, hNondegenerate⟩
  let n := Module.finrank F W
  have he : n = k + (n - k) := by dsimp [n]; omega
  have hc := UnitaryOrder.Form.plane_count hq hF k (n - k) b he
  rw [← he] at hc
  have hQ : 1 < (q : ℤ) := by exact_mod_cast hq.one_lt
  have hpos (j : ℕ) := (UnitaryOrder.orders_pos (q : ℤ) hQ j).ne'
  have hratio := Int.ediv_eq_of_eq_mul_left (mul_ne_zero (hpos k) (hpos (n - k)))
    (hc.symm.trans (mul_assoc ..))
  simpa only [UnitaryOrder.orders_closed, UnitaryOrder.Form.Planes, UnitaryOrder.Form.Regular, b, n]
    using hratio.symm

end MetaMathlibExt
