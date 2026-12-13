/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubgroupConjugates
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Covering.BasedIsomorphism
public import MathlibExt.Topology.Covering.NumberOfSheets
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Product
import Mathlib.Tactic

/-! # Connected finite coverings of the Klein bottle

The horizontal period, the least positive height, and a normalized twist determine the actual
marked plane quotient. Forgetting the mark acts differently at even and odd height. We compute
that action, identify both possible total spaces, and count actual over-base equivalence classes.
A deck transformation fixes the map to the base, not necessarily a chosen point over the origin.

## Reference

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, pp. 67–71 and Example 1.42, p. 74. Exercise 20, p. 81, asks for two
  nonnormal examples. The complete finite classification, affine charts and counts are derived.
-/

public section

noncomputable section

open Function Set Topology

namespace KleinSheets

private abbrev Z :=
  Multiplicative ℤ

abbrev Grid :=
  Multiplicative ℤ ⋊[zpowersHom _ (MulEquiv.inv (Multiplicative ℤ))] Multiplicative ℤ

abbrev pair (a b : ℤ) : Grid :=
  ⟨.ofAdd a, .ofAdd b⟩

private abbrev x (g : Grid) :=
  g.left.toAdd

private abbrev y (g : Grid) :=
  g.right.toAdd

private lemma extG {g h : Grid} (a : x g = x h) (b : y g = y h) : g = h :=
  SemidirectProduct.ext a b

private def sign (b : ℤ) : ℤ :=
  if b % 2 = 0 then 1 else -1

private lemma sgn_alt (b : ℤ) : sign b = 1 ∨ sign b = -1 := by unfold sign; split <;> simp

private lemma act (b a : ℤ) :
    ((zpowersHom _ (MulEquiv.inv Z) (.ofAdd b)) (.ofAdd a)).toAdd = sign b * a := by
  have sq : (MulEquiv.inv Z : MulAut Z) ^ (2 : ℤ) = 1 := by ext t; exact inv_inv t
  rcases Int.even_or_odd' b with ⟨k, h | h⟩
  · simp [h, zpowersHom, zpow_mul, sq, sign]
  · simp [h, zpowersHom, zpow_add, zpow_mul, sq, sign]

private lemma xm (g h : Grid) : x (g * h) = x g + sign (y g) * x h := by
  change x g + _ = _
  rw [← act]; rfl

private lemma ym (g h : Grid) : y (g * h) = y g + y h := by rfl

private lemma yi (g : Grid) : y g⁻¹ = -y g := by rfl

private lemma yp (g : Grid) (k : ℤ) : y (g ^ k) = k * y g :=
  congrArg Multiplicative.toAdd
      (map_zpow (SemidirectProduct.rightHom : Grid →* Z) g k) |>.trans
    (zsmul_eq_mul ..)

private abbrev hor (a : ℤ) :=
  pair a 0

private lemma hor_add (a b : ℤ) : hor (a + b) = hor a * hor b := by
  apply extG <;> simp [hor, pair, x, y]

private lemma hor_inv (a : ℤ) : (hor a)⁻¹ = hor (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← hor_add]; simp

private lemma hpz (a k : ℤ) : (hor a) ^ k = hor (k * a) := by
  let f : Z →* Grid := SemidirectProduct.inl
  exact (map_zpow f (Multiplicative.ofAdd a) k).symm.trans (congrArg hor (zsmul_eq_mul ..))

private lemma cross (g : Grid) (a : ℤ) : g * hor a = hor (sign (y g) * a) * g := by
  apply extG <;> simp only [xm, ym]
  · change x g + sign (y g) * a = sign (y g) * a + sign 0 * x g; simp [sign, add_comm]
  · change _ + 0 = 0 + _; simp

private lemma first (a : ℤ) (g : Grid) : x (hor a * g) = a + x g := by
  rw [xm]
  change a + sign 0 * x g = _; simp [sign]

private lemma sameLevel {g h : Grid} (he : y g = y h) : g = hor (x g - x h) * h := by
  apply extG
  · rw [first]; abel
  · change _ = 0 + y h; simpa using he

/-! ## The two generators and the index -/

structure Code where
  d : ℕ+
  m : ℕ+
  r : Fin d
  deriving DecidableEq

private abbrev step (c : Code) :=
  pair (c.r.val : ℤ) (c.m.val : ℤ)

private def word (c : Code) (a b : ℤ) :=
  hor (c.d.val * a) * (step c) ^ b

private lemma wy (c : Code) (a b : ℤ) : y (word c a b) = b * c.m.val := by
  rw [word, ym, yp]; exact zero_add _

private lemma wx (c : Code) (a b : ℤ) : x (word c a b) = c.d.val * a + x (step c ^ b) :=
  first ..

private lemma combine (c : Code) (a b h k : ℤ) :
    word c a b * word c h k = word c (a + sign (y (step c ^ b)) * h) (b + k) := by
  unfold word
  rw [mul_assoc, ← mul_assoc (step c ^ b), cross, mul_assoc (hor (sign _ * _)), ← zpow_add,
    ← mul_assoc, ← hor_add]
  congr 2; ring

def subgroup (c : Code) : Subgroup Grid where
  carrier := {g | ∃ a b, word c a b = g}
  one_mem' := ⟨0, 0, by simp [word]⟩
  mul_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨h, k, rfl⟩; exact ⟨_, _, (combine ..).symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩; let t := sign (y (step c ^ b)); refine ⟨-(t * a), -b, ?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [combine]
    have ht : a + t * (-(t * a)) = 0 := by
      rcases sgn_alt (y (step c ^ b)) with h | h <;> simp [t, h]
    change word c (a + t * (-(t * a))) (b + -b) = 1; rw [ht, add_neg_cancel]; simp [word]

private lemma memStep (c : Code) : step c ∈ subgroup c :=
  ⟨0, 1, by simp [word]⟩

private lemma memHor (c : Code) (v : ℤ) : hor v ∈ subgroup c ↔ (c.d.val : ℤ) ∣ v := by
  constructor
  · rintro ⟨a, b, h⟩; have h₁ := congrArg y h; rw [wy] at h₁; change _ = 0 at h₁
    have eq : b = 0 := (mul_eq_zero.mp h₁).resolve_right (by exact_mod_cast c.m.ne_zero)
    subst b; exact ⟨a, by simpa [word] using (congrArg x h).symm⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, 0, by simp [word]⟩

private lemma memLevel (c : Code) (v : ℤ) :
    pair v (c.m.val : ℤ) ∈ subgroup c ↔ (c.d.val : ℤ) ∣ v - c.r.val := by
  constructor
  · rintro ⟨a, b, h⟩; have h₁ := congrArg y h; rw [wy] at h₁; change _ = (c.m.val : ℤ) at h₁
    have hb : b = 1 :=
      by
      have hn : (c.m.val : ℤ) ≠ 0 := by exact_mod_cast c.m.ne_zero
      exact mul_right_cancel₀ hn (h₁.trans (one_mul _).symm)
    subst b; have e := congrArg x h; rw [wx, zpow_one] at e
    change _ + (c.r.val : ℤ) = v at e; exact ⟨a, by omega⟩
  · rintro ⟨a, h⟩; refine ⟨a, 1, extG ?_ ?_⟩
    · rw [wx, zpow_one]; change _ + (c.r.val : ℤ) = v; omega
    · rw [wy, one_mul]; rfl

private lemma height_mem (c : Code) {g : Grid} (h : g ∈ subgroup c) : (c.m.val : ℤ) ∣ y g :=
  by obtain ⟨a, b, rfl⟩ := h; exact ⟨b, (wy c a b).trans (mul_comm ..)⟩

private lemma bound_eq {n : ℕ} (i j : Fin n) (h : (n : ℤ) ∣ (i.val : ℤ) - j.val) : i = j := by
  have hh : (j.val : ℤ) ≡ (i.val : ℤ) [ZMOD n] := Int.modEq_iff_dvd.mpr h
  change (j.val : ℤ) % (n : ℤ) = (i.val : ℤ) % (n : ℤ) at hh
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at hh
  exact Fin.ext (by exact_mod_cast hh.symm)

open scoped Fin.IntCast in
private abbrev remFin (n : ℕ+) (a : ℤ) : Fin n := (a : Fin n)

private lemma rem_coe (n : ℕ+) (a : ℤ) : ((remFin n a).val : ℤ) = a % n.val := by
  rw [remFin, Fin.val_intCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast n.ne_zero))]

private lemma factor (c : Code) (g : Grid) :
    ∃ i : Fin c.d, ∃ j : Fin c.m, ∃ h ∈ subgroup c, g = h * pair i.val j.val := by
  let b := y g / c.m.val; let g' := (step c ^ b)⁻¹ * g
  have hy : y g' = (remFin c.m (y g)).val := by
    change y ((step c ^ b)⁻¹ * g) = _
    rw [ym, yi, yp, rem_coe]; change -(y g / c.m.val * (c.m.val : ℤ)) + y g = _
    rw [mul_comm]; have e := Int.emod_add_mul_ediv (y g) c.m.val; omega
  let a := x g' / c.d.val; let u := remFin c.d (x g'); let v := remFin c.m (y g)
  have hh : g' = hor (c.d.val * a) * pair u.val v.val :=
    by
    apply extG
    · rw [first]; change x g' = c.d.val * (x g' / c.d.val) + (u.val : ℤ); rw [rem_coe]
      have e := Int.emod_add_mul_ediv (x g') c.d.val; omega
    · change _ = 0 + (v.val : ℤ); rw [zero_add]; exact hy
  refine
    ⟨u, v, step c ^ b * hor (c.d.val * a),
      (subgroup c).mul_mem ((subgroup c).zpow_mem (memStep c) _)
        ((memHor ..).mpr (dvd_mul_right ..)),
      ?_⟩
  rw [mul_assoc, ← hh]; exact (mul_inv_cancel_left ..).symm

def cosets (c : Code) : (Fin c.d × Fin c.m) ≃ (Grid ⧸ subgroup c) := by
  let f (u : Fin c.d × Fin c.m) : Grid ⧸ subgroup c := ((pair u.1.val u.2.val)⁻¹ : Grid)
  apply Equiv.ofBijective f; constructor
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    have he : pair i.val j.val * (pair k.val l.val)⁻¹ ∈ subgroup c := by
      simpa only [inv_inv] using QuotientGroup.eq.mp h
    have hh := height_mem c he; rw [ym, yi] at hh; have hv : j = l := bound_eq j l hh
    subst l
    have hx : pair i.val j.val * (pair k.val j.val)⁻¹ = hor (i.val - k.val) := by
      rw [show pair i.val j.val = hor ((i.val : ℤ) - k.val) * pair k.val j.val from
          sameLevel (g := pair i.val j.val) (h := pair k.val j.val) rfl,
        mul_inv_cancel_right]
    rw [hx] at he; exact Prod.ext (bound_eq i k ((memHor ..).mp he)) rfl
  · intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      obtain ⟨i, j, h, hh, e⟩ := factor c g⁻¹
      refine ⟨(i, j), QuotientGroup.eq.mpr ?_⟩
      have et : g = (pair i.val j.val)⁻¹ * h⁻¹ := by rw [← mul_inv_rev, e.symm, inv_inv]
      change ((pair i.val j.val)⁻¹)⁻¹ * g ∈ subgroup c
      rw [inv_inv, et, mul_inv_cancel_left]; exact (subgroup c).inv_mem hh

theorem index (c : Code) : (subgroup c).index = c.d.val * c.m.val := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr (cosets c), Nat.card_prod, Nat.card_fin,
    Nat.card_fin]

private abbrev horiz (H : Subgroup Grid) :=
  H.comap (SemidirectProduct.inl : Z →* Grid)

private abbrev highs (H : Subgroup Grid) :=
  H.map (SemidirectProduct.rightHom : Grid →* Z)

private lemma period (S : Subgroup Z) :
    ∀ a : ℤ, Multiplicative.ofAdd a ∈ S ↔ (S.index : ℤ) ∣ a := by
  let A : AddSubgroup ℤ := AddSubgroup.toSubgroup.symm S
  obtain ⟨v, hv⟩ := (A.isAddCyclic_iff_exists_zmultiples_eq).mp inferInstance
  have he : A = AddSubgroup.zmultiples (v.natAbs : ℤ) := by
    rw [Int.zmultiples_natAbs]
    exact hv.symm
  have hi : S.index = v.natAbs := by
    change A.index = _
    rw [he, Int.index_zmultiples, Int.natAbs_natCast]
  intro a; rw [hi]; change a ∈ A ↔ _; rw [he, Int.mem_zmultiples_iff]

private lemma highs_mem (H : Subgroup Grid) (k : ℤ) :
    Multiplicative.ofAdd k ∈ highs H ↔ ∃ a, pair a k ∈ H := by
  constructor
  · rintro ⟨g, hg, e⟩; refine ⟨x g, ?_⟩
    exact (show pair (x g) k = g from extG rfl (congrArg Multiplicative.toAdd e.symm)) ▸ hg
  · rintro ⟨a, h⟩; exact ⟨_, h, rfl⟩

private lemma recoverD (c : Code) : (horiz (subgroup c)).index = c.d.val := by
  apply Nat.dvd_antisymm <;> zify
  · exact (period _ _).mp ((memHor ..).mpr (dvd_refl _))
  · exact (memHor ..).mp ((period (horiz (subgroup c)) _).mpr (dvd_refl _))

private lemma recoverM (c : Code) : (highs (subgroup c)).index = c.m.val := by
  apply Nat.dvd_antisymm <;> zify
  · exact (period _ _).mp ((highs_mem ..).mpr ⟨_, memStep c⟩)
  · obtain ⟨a, h⟩ := (highs_mem ..).mp ((period (highs (subgroup c)) _).mpr (dvd_refl _))
    exact height_mem c h

theorem injective : Injective subgroup := by
  rintro ⟨d, m, r⟩ ⟨d', m', r'⟩ h
  have hd :=
    (recoverD ⟨d, m, r⟩).symm.trans
      ((congrArg (fun H ↦ (horiz H).index) h).trans (recoverD ⟨d', m', r'⟩))
  have hm :=
    (recoverM ⟨d, m, r⟩).symm.trans
      ((congrArg (fun H ↦ (highs H).index) h).trans (recoverM ⟨d', m', r'⟩))
  obtain rfl : d = d' := Subtype.ext hd; obtain rfl : m = m' := Subtype.ext hm
  have hh := memStep (Code.mk d m r); rw [h] at hh
  obtain rfl : r = r' := bound_eq r r' ((memLevel ⟨d, m, r'⟩ r.val).mp hh); rfl

theorem exists_code (H : Subgroup Grid) [H.FiniteIndex] : ∃ c, subgroup c = H := by
  have hr : Surjective (SemidirectProduct.rightHom : Grid →* Z) := fun k ↦
    ⟨pair 0 k.toAdd, rfl⟩
  have : (highs H).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective H hr
  let d : ℕ+ := ⟨(horiz H).index, Nat.pos_of_ne_zero Subgroup.index_ne_zero⟩
  let m : ℕ+ := ⟨(highs H).index, Nat.pos_of_ne_zero Subgroup.index_ne_zero⟩
  obtain ⟨r, hr'⟩ := (highs_mem H m.val).mp ((period _ _).mpr (dvd_refl _))
  let c : Code := ⟨d, m, remFin d r⟩
  have hs : step c ∈ H :=
    by
    have ha : hor ((c.r.val : ℤ) - r) ∈ H :=
      (period (horiz H) _).mpr
        (by
          rw [show (c.r.val : ℤ) = _ from rem_coe d r]
          exact Int.modEq_iff_dvd.mp (Int.mod_modEq ..).symm)
    rw [show step c = hor ((c.r.val : ℤ) - r) * pair r m.val from
        sameLevel (g := step c) (h := pair r m.val) rfl]
    exact H.mul_mem ha hr'
  have horiz_iff (z : ℤ) : hor z ∈ H ↔ (d.val : ℤ) ∣ z := period (horiz H) z
  refine ⟨c, le_antisymm ?_ ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    exact H.mul_mem ((horiz_iff _).mpr (dvd_mul_right ..)) (H.zpow_mem hs _)
  · intro g hg; have hy : (m.val : ℤ) ∣ y g := (period (highs H) _).mp ⟨g, hg, rfl⟩
    obtain ⟨b, hb⟩ := hy
    let t := (step c) ^ b; have e : y g = y t := by rw [yp]; exact hb.trans (mul_comm ..)
    have eq := sameLevel e
    have hh : hor (x g - x t) ∈ H := by
      have h₁ := H.mul_mem hg (H.inv_mem (H.zpow_mem hs b)); change g * t⁻¹ ∈ H at h₁
      rwa [eq, mul_inv_cancel_right] at h₁
    obtain ⟨a, ha⟩ := (horiz_iff _).mp hh
    exact ⟨a, b, by change hor (_ * a) * t = g; rw [← ha]; exact eq.symm⟩

instance finiteIndex (c : Code) : (subgroup c).FiniteIndex :=
  ⟨by rw [index]; positivity⟩

private lemma le_iff (c : Code) (H : Subgroup Grid) :
    subgroup c ≤ H ↔ hor c.d.val ∈ H ∧ step c ∈ H := by
  constructor
  · intro h; exact ⟨h ((memHor ..).mpr (dvd_refl _)), h (memStep _)⟩
  · rintro ⟨hh, hs⟩ _ ⟨a, b, rfl⟩; apply H.mul_mem _ (H.zpow_mem hs _)
    rw [mul_comm (c.d.val : ℤ), ← hpz]; exact H.zpow_mem hh _

/-! ## Conjugacy and normality in the grid group -/

private def affine (g : Grid) (m r : ℤ) :=
  (1 - sign m) * x g + sign (y g) * r

private lemma conjPair (g : Grid) (r m : ℤ) :
    MulAut.conj g (pair r m) = pair (affine g m r) m := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]; apply extG <;> simp only [xm, ym]
  · change x g + sign (y g) * r = affine g m r + sign m * x g; unfold affine; ring
  · exact add_comm ..

private def conjugated (g : Grid) (c : Code) : Code :=
  ⟨c.d, c.m, remFin c.d (affine g c.m.val c.r.val)⟩

private lemma image (g : Grid) (c : Code) :
    (subgroup c).map (MulAut.conj g) = subgroup (conjugated g c) := by
  apply Subgroup.eq_of_index_dvd_index
  · rw [Subgroup.map_le_iff_le_comap, le_iff]; constructor
    · change MulAut.conj g (pair c.d.val 0) ∈ subgroup (conjugated g c); rw [conjPair]
      apply (memHor ..).mpr; change (c.d.val : ℤ) ∣ affine g 0 c.d.val; simp [affine, sign]
      split <;> simp
    · change MulAut.conj g (pair c.r.val c.m.val) ∈ subgroup (conjugated g c)
      rw [conjPair]; apply (memLevel ..).mpr
      change (c.d.val : ℤ) ∣ affine g c.m.val c.r.val - (↑(remFin _ _).val : ℤ)
      rw [rem_coe]; exact Int.modEq_iff_dvd.mp (Int.mod_modEq ..)
  · rw [Subgroup.index_map_equiv, index, index]; exact dvd_refl _

private lemma eqResidue {d m : ℕ+} {r s : Fin d} {g : Grid} :
    conjugated g ⟨d, m, r⟩ = ⟨d, m, s⟩ ↔ affine g m.val r.val ≡ s.val [ZMOD d.val] := by
  have hh : (s.val : ℤ) % (d.val : ℤ) = s.val :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.isLt)
  change Code.mk d m (remFin d (affine g m.val r.val)) = Code.mk d m s ↔ _
  simp only [Code.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]; change _ ↔ _ % _ = _ % _
  rw [hh, ← rem_coe]; exact Nat.cast_inj.symm

lemma conjugate_sizes {c e : Code} (h : subgroup e ∈ (subgroup c).conjugateSubgroups) :
    c.d = e.d ∧ c.m = e.m := by
  obtain ⟨g, h⟩ := h
  change (subgroup c).map (MulAut.conj g) = subgroup e at h
  rw [image] at h; have eq := injective h
  exact
    ⟨show (conjugated g c).d = e.d from congrArg Code.d eq,
      show (conjugated g c).m = e.m from congrArg Code.m eq⟩

private lemma odd_test (d : ℕ+) (r s : ℤ) :
    (∃ a b : ℤ, 2 * a + sign b * r ≡ s [ZMOD d.val]) ↔ (↑(Nat.gcd d.val 2) : ℤ) ∣ s - r := by
  let k : ℕ := d.val.gcd 2
  have hd : (k : ℤ) ∣ d.val := by exact_mod_cast Nat.gcd_dvd_left d.val 2
  have ht : (k : ℤ) ∣ 2 := by exact_mod_cast Nat.gcd_dvd_right d.val 2
  constructor
  · rintro ⟨a, b, h⟩; have e := hd.trans (Int.modEq_iff_dvd.mp h)
    rcases sgn_alt b with hb | hb <;> rw [hb] at e
    · convert dvd_add e (dvd_mul_of_dvd_left ht a) using 1; ring
    · convert dvd_add e (dvd_mul_of_dvd_left ht (a - r)) using 1; ring
  · rintro ⟨v, hv⟩; have bez := Int.gcd_eq_gcd_ab (d.val : ℤ) 2
    change (k : ℤ) = _ at bez
    refine ⟨(d.val : ℤ).gcdB 2 * v, 0, Int.modEq_iff_dvd.mpr ⟨(d.val : ℤ).gcdA 2 * v, ?_⟩⟩
    change s - (2 * (_ * v) + 1 * r) = _; rw [bez] at hv; linear_combination hv

@[expose] def SameClass (c e : Code) :=
  c.d = e.d ∧
    c.m = e.m ∧
      (if c.m.val % 2 = 0 then
        (c.r.val : ℤ) ≡ e.r.val [ZMOD c.d.val] ∨ -(c.r.val : ℤ) ≡ e.r.val [ZMOD c.d.val]
      else (↑(c.d.val.gcd 2) : ℤ) ∣ (e.r.val : ℤ) - c.r.val)

instance decSameClass (c e : Code) : Decidable (SameClass c e) := by
  unfold SameClass
  infer_instance

theorem conjugate_iff (c e : Code) :
    subgroup e ∈ (subgroup c).conjugateSubgroups ↔ SameClass c e := by
  rcases c with ⟨d, m, r⟩; rcases e with ⟨d', m', s⟩
  by_cases hd : d = d' <;> by_cases hm : m = m'
  all_goals
    try exact ⟨fun h ↦ False.elim (hd (conjugate_sizes h).1), fun h ↦ False.elim (hd h.1)⟩
  all_goals
    try exact ⟨fun h ↦ False.elim (hm (conjugate_sizes h).2), fun h ↦ False.elim (hm h.2.1)⟩
  subst d'; subst m'; unfold SameClass
  change (∃ g : Grid, (subgroup _).map (MulAut.conj g) = subgroup _) ↔ _
  simp only [image, injective.eq_iff, eqResidue, true_and]
  by_cases h : m.val % 2 = 0
  · rw [ite_eq_left h]; have hs : sign (m.val : ℤ) = 1 := ite_eq_left (by exact_mod_cast h)
    simp only [affine, hs, sub_self, zero_mul, zero_add]; constructor
    · rintro ⟨g, hg⟩; rcases sgn_alt (y g) with he | he <;> simp_all
    · rintro (ha | ha)
      · exact ⟨pair 0 0, by change 1 * (r.val : ℤ) ≡ _ [ZMOD _]; rwa [one_mul]⟩
      · exact ⟨pair 0 1, by change (-1) * (r.val : ℤ) ≡ _ [ZMOD _]; rwa [neg_one_mul]⟩
  · rw [ite_eq_right h, ← odd_test]
    have hs : sign (m.val : ℤ) = -1 := ite_eq_right (by exact_mod_cast h)
    simp only [affine, hs]; constructor
    · rintro ⟨g, hg⟩; exact ⟨x g, y g, by convert hg using 2; ring⟩
    · rintro ⟨a, b, hg⟩
      exact
        ⟨pair a b, by
          change (1 - (-1)) * a + sign b * (r.val : ℤ) ≡ _ [ZMOD _]
          convert hg using 2; ring⟩

theorem normal_iff (c : Code) :
    (subgroup c).Normal ↔
      (if c.m.val % 2 = 0 then (c.d.val : ℤ) ∣ 2 * c.r.val else (c.d.val : ℤ) ∣ 2) := by
  rcases c with ⟨d, m, r⟩; rw [Subgroup.normal_iff_map_conj_eq]
  simp only [image, injective.eq_iff, eqResidue, Int.modEq_iff_dvd]
  by_cases h : m.val % 2 = 0
  · rw [ite_eq_left h]; have hs : sign (m.val : ℤ) = 1 := ite_eq_left (by exact_mod_cast h)
    simp only [affine, hs, sub_self, zero_mul, zero_add]; constructor
    · intro hh; have e := hh (pair 0 1); change _ ∣ (r.val : ℤ) - (-1) * r.val at e
      convert e using 1; ring
    · intro hh g; rcases sgn_alt (y g) with hb | hb <;> rw [hb]
      · simp
      · convert hh using 1; ring
  · rw [ite_eq_right h]
    have hs : sign (m.val : ℤ) = -1 := ite_eq_right (by exact_mod_cast h)
    simp only [affine, hs]; constructor
    · intro hh; have e := hh (pair (-1) 0)
      change _ ∣ (r.val : ℤ) - ((1 - (-1)) * (-1) + 1 * r.val) at e; convert e using 1; ring
    · intro hh g; rcases sgn_alt (y g) with hb | hb <;> rw [hb]
      · convert dvd_mul_of_dvd_left hh (-x g) using 1; ring
      · convert dvd_mul_of_dvd_left hh ((r.val : ℤ) - x g) using 1; ring

/-! ## Plane quotients as actual covering spaces -/

local notation "Plane" => ℝ × ℝ

private def motion (g : Grid) (z : Plane) : Plane :=
  ((x g : ℝ) + (sign (y g) : ℝ) * z.1, (y g : ℝ) + z.2)

private lemma sign_add (a b : ℤ) : sign (a + b) = sign a * sign b := by
  unfold sign
  split_ifs <;> omega

instance gridAction : MulAction Grid Plane where
  smul g z := ((g.left.toAdd : ℝ) + (↑(if g.right.toAdd % 2 = 0 then (1 : ℤ) else -1) : ℝ) * z.1,
    (g.right.toAdd : ℝ) + z.2)
  one_smul z := by
    change motion 1 z = z; unfold motion
    change ((↑(0 : ℤ) : ℝ) + (↑(sign 0) : ℝ) * z.1, (↑(0 : ℤ) : ℝ) + z.2) = z; simp [sign]
  mul_smul g h z := by
    change motion (g * h) z = motion g (motion h z)
    ext <;> simp [motion, xm, ym, sign_add] <;> ring

private lemma motion_apply (g : Grid) (z : Plane) :
    g • z = ((x g : ℝ) + (sign (y g) : ℝ) * z.1, (y g : ℝ) + z.2) := by rfl

instance gridContinuous : ContinuousConstSMul Grid Plane :=
  ⟨fun _g ↦
    (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
      (continuous_const.add continuous_snd)⟩

instance gridFree : IsCancelSMul Grid Plane :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g z e ↦
    by
    rw [motion_apply, Prod.mk.injEq] at e; rcases e with ⟨a, b⟩
    have h : y g = 0 := by exact_mod_cast (show (y g : ℝ) = 0 by linarith)
    rw [h] at a
    have h₁ : x g = 0 := by
      simpa [sign] using a
    exact extG h₁ h

private lemma bounded_coords {K : Set Plane} (h : IsCompact K) :
    ∃ n : ℕ, ∀ z ∈ K, |z.1| ≤ n ∧ |z.2| ≤ n := by
  obtain ⟨a, ha⟩ := h.bddAbove_image (continuous_fst.abs.continuousOn)
  obtain ⟨b, hb⟩ := h.bddAbove_image (continuous_snd.abs.continuousOn)
  obtain ⟨n, hn⟩ := exists_nat_gt (max a b)
  refine
    ⟨n, fun z hz ↦
      ⟨(ha ⟨_, hz, rfl⟩).trans ((le_max_left ..).trans hn.le),
        (hb ⟨_, hz, rfl⟩).trans ((le_max_right ..).trans hn.le)⟩⟩

private lemma gridProper : ProperlyDiscontinuousSMul Grid Plane where
  finite_disjoint_inter_image := by
    intro K L hK hL; obtain ⟨a, ha⟩ := bounded_coords hK
    obtain ⟨b, hb⟩ := bounded_coords hL
    let B := (a : ℤ) + b; let f (g : Grid) := (x g, y g)
    apply
      (((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).preimage (f := f)
          (fun _ _ _ _ h ↦ extG (congrArg Prod.fst h) (congrArg Prod.snd h))).subset
    rintro g ⟨_, ⟨z, hz, rfl⟩, hgz⟩; obtain ⟨hx, hy⟩ := ha z hz
    obtain ⟨hx', hy'⟩ := hb _ hgz
    change |(x g : ℝ) + (sign (y g) : ℝ) * z.1| ≤ b at hx'
    change |(y g : ℝ) + z.2| ≤ b at hy'; rw [abs_le] at hx hy hx' hy'
    change (-((a : ℤ) + b) ≤ x g ∧ x g ≤ a + b) ∧ (-((a : ℤ) + b) ≤ y g ∧ y g ≤ a + b)
    have Bx : -((a : ℝ) + b) ≤ (x g : ℝ) ∧ (x g : ℝ) ≤ a + b := by
      rcases sgn_alt (y g) with he | he <;> rw [he] at hx' <;> push_cast at hx' <;>
          constructor <;>
        linarith
    have By : -((a : ℝ) + b) ≤ (y g : ℝ) ∧ (y g : ℝ) ≤ a + b := by constructor <;> linarith
    exact_mod_cast And.intro Bx By

attribute [local instance] gridProper

abbrev Bottle :=
  MulAction.orbitRel.Quotient Grid Plane

abbrev topPoint : Plane → Bottle :=
  Quotient.mk _

private lemma gridCover : IsQuotientCoveringMap topPoint Grid :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

abbrev Space (H : Subgroup Grid) :=
  MulAction.orbitRel.Quotient H Plane

abbrev point (H : Subgroup Grid) : Plane → Space H :=
  Quotient.mk _

private instance subCont (H : Subgroup Grid) : ContinuousConstSMul H Plane :=
  ⟨fun g ↦ continuous_const_smul (g.val : Grid)⟩

private instance subFree (H : Subgroup Grid) : IsCancelSMul H Plane :=
  ⟨fun {g h z} e ↦ Subtype.ext (IsCancelSMul.right_cancel' g.val h.val z e)⟩

private lemma subCover (H : Subgroup Grid) : IsQuotientCoveringMap (point H) H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

def projection (H : Subgroup Grid) : C(Space H, Bottle) where
  toFun := Quotient.lift topPoint (fun _ _ h ↦ Quotient.sound (MulAction.orbitRel_subgroup_le H h))
  continuous_toFun := continuous_quot_lift _ gridCover.continuous

private lemma project_point (H : Subgroup Grid) (z : Plane) :
    projection H (point H z) = topPoint z := by rfl

private instance quotientLPC : LocallyPathConnectedSpace Bottle :=
  gridCover.toIsQuotientMap.locallyPathConnectedSpace

private instance spacePC (H : Subgroup Grid) : PathConnectedSpace (Space H) :=
  (subCover H).surjective.pathConnectedSpace (subCover H).continuous

private instance compactQuot (H : Subgroup Grid) [H.FiniteIndex] : CompactSpace (Space H) := by
  let d := (horiz H).index; let v := (H.comap (SemidirectProduct.inr : Z →* Grid)).index
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (Subgroup.index_ne_zero (H := horiz H)))
  have hv : 0 < (v : ℝ) := by
    exact_mod_cast
      (Nat.pos_of_ne_zero
        (Subgroup.index_ne_zero (H := H.comap (SemidirectProduct.inr : Z →* Grid))))
  let K : Set Plane := Icc 0 (d : ℝ) ×ˢ Icc 0 (2 * (v : ℝ))
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  constructor
  have eq : point H '' K = univ :=
    by
    apply Set.eq_univ_of_forall; intro w; obtain ⟨z, rfl⟩ := (subCover H).surjective w
    let a := ⌊z.1 / d⌋; let b := ⌊z.2 / (2 * v)⌋
    let g := pair (-(d : ℤ) * a) (-(2 * (v : ℤ)) * b)
    have hg : g ∈ H :=
      by
      have gx : hor (-(d : ℤ) * a) ∈ H := (period (horiz H) _).mpr ⟨-a, by ring⟩
      have gy : pair 0 (-(2 * (v : ℤ)) * b) ∈ H :=
        (period (H.comap (SemidirectProduct.inr : Z →* Grid)) _).mpr ⟨-2 * b, by ring⟩
      have e : g = hor (-(d : ℤ) * a) * pair 0 (-(2 * (v : ℤ)) * b) :=
        by
        apply extG
        · rw [first]; change _ = _ + 0; rw [add_zero]; rfl
        · rw [ym]; change _ = 0 + (-(2 * (v : ℤ)) * b); rw [zero_add]; rfl
      rw [e]; exact H.mul_mem gx gy
    have hgn : sign (y g) = 1 := by
      change sign (-(2 * (v : ℤ)) * b) = _; unfold sign
      rw [ite_eq_left]; exact Int.emod_eq_zero_of_dvd ⟨-(v : ℤ) * b, by ring⟩
    refine ⟨g • z, ?_, (subCover H).map_smul ⟨g, hg⟩⟩
    rw [motion_apply, hgn]; have ax := (le_div_iff₀ hd).mp (Int.floor_le (z.1 / d))
    have ax' := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (z.1 / d))
    have h2 : 0 < 2 * (v : ℝ) := by positivity
    have by₀ := (le_div_iff₀ h2).mp (Int.floor_le (z.2 / (2 * v)))
    have by₁ := (div_lt_iff₀ h2).mp (Int.lt_floor_add_one (z.2 / (2 * v)))
    change ((_ : ℝ) ∈ Icc _ _) ∧ ((_ : ℝ) ∈ Icc _ _)
    change
      ((↑(-(d : ℤ) * a) : ℝ) + (↑(1 : ℤ) : ℝ) * z.1 ∈ Icc 0 (d : ℝ)) ∧
        ((↑(-(2 * (v : ℤ)) * b) : ℝ) + z.2 ∈ Icc (0 : ℝ) (2 * (v : ℝ)))
    dsimp [a, b] at *; push_cast; constructor <;> constructor <;> nlinarith
  exact eq ▸ hk.image (subCover H).continuous

theorem covering (H : Subgroup Grid) [H.FiniteIndex] : IsCoveringMap (projection H) := by
  have h : IsLocalHomeomorph ((projection H) ∘ point H) :=
    gridCover.isCoveringMap.isLocalHomeomorph
  have hc :=
    (h.isLocalHomeomorphOn (s := univ)).of_comp_right
      (subCover H).isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ, (subCover H).surjective.range_eq] at hc
  exact
    isLocalHomeomorph_iff_isCoveringMap.mp
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hc)

/-! ## Classifying marked and unmarked covering maps -/

abbrev origin : Bottle :=
  topPoint 0

private abbrev baseLift : topPoint ⁻¹' { origin } :=
  ⟨0, rfl⟩

def gridEquiv : FundamentalGroup Bottle origin ≃* Grid :=
  (gridCover.fundamentalGroupEquiv baseLift).trans (MulEquiv.inv' Grid).symm

private lemma endpoint (γ : FundamentalGroup Bottle origin) :
    (gridEquiv γ)⁻¹ • (0 : Plane) =
      (gridCover.isCoveringMap.monodromy γ.asHom baseLift).val := by
  change ((gridCover.fundamentalGroupToMulOpposite baseLift γ).unop⁻¹)⁻¹ • (0 : Plane) = _
  rw [inv_inv]
  exact gridCover.unop_fundamentalGroupToMulOpposite_smul (e := baseLift) (γ := γ)

def markAt (H : Subgroup Grid) (g : Grid) : projection H ⁻¹' { origin } :=
  ⟨point H (g • (0 : Plane)), gridCover.map_smul g⟩

private lemma fiber_all (H : Subgroup Grid) (e : projection H ⁻¹' { origin }) :
    ∃ g, markAt H g = e := by
  obtain ⟨z, hz⟩ := (subCover H).surjective e.val
  have hb : topPoint z = topPoint 0 := (congrArg (projection H) hz).trans e.property
  obtain ⟨g, hg⟩ := gridCover.apply_eq_iff_mem_orbit.mp hb
  exact ⟨g, Subtype.ext ((congrArg (point H) hg).trans hz)⟩

private lemma point_eq (H : Subgroup Grid) (g h : Grid) :
    point H (g • (0 : Plane)) = point H (h • (0 : Plane)) ↔ g * h⁻¹ ∈ H := by
  rw [(subCover H).apply_eq_iff_mem_orbit]; constructor
  · rintro ⟨k, he⟩; change k.val • (h • (0 : Plane)) = g • (0 : Plane) at he
    rw [← mul_smul] at he; have e := IsCancelSMul.right_cancel' _ _ _ he
    rw [← e, mul_inv_cancel_right]; exact k.property
  · intro h₁
    exact
      ⟨⟨g * h⁻¹, h₁⟩, by
        change (g * h⁻¹) • (h • (0 : Plane)) = _
        rw [← mul_smul, inv_mul_cancel_right]⟩

private lemma monodromy_model (H : Subgroup Grid) [H.FiniteIndex] (g : Grid)
    (γ : FundamentalGroup Bottle origin) :
    ((covering H).monodromy γ.asHom (markAt H g)).val =
      point H ((g * (gridEquiv γ)⁻¹) • (0 : Plane)) := by
  obtain ⟨c, h⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  obtain rfl : γ = .of (.mk c) := CategoryTheory.End.ext h.symm
  let h₁ := gridCover.isCoveringMap
  let L := h₁.liftPath c.toContinuousMap (0 : Plane) c.source
  let path : C(unitInterval, Space H) :=
    ⟨fun t ↦ point H (g • L t),
      (subCover H).continuous.comp ((continuous_const_smul g).comp L.continuous)⟩
  have proj : projection H ∘ path = c :=
    funext fun t ↦ (gridCover.map_smul g).trans (congrFun (h₁.liftPath_lifts ..) t)
  have start : path 0 = (markAt H g).val :=
    congrArg (fun v : Plane ↦ point H (g • v)) (h₁.liftPath_zero ..)
  rw [(covering H).monodromy_eq_apply_one (Γ := path) proj start, mul_smul]
  apply congrArg (fun z : Plane ↦ point H (g • z)); exact (endpoint (.of (.mk c))).symm

variable {E : Type*} [TopologicalSpace E] {p : E → Bottle}

def lattice (hp : IsCoveringMap p) (e : p ⁻¹' { origin }) : Subgroup Grid :=
  (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range.map gridEquiv.toMonoidHom

private lemma mapped_mem (hp : IsCoveringMap p) (e : p ⁻¹' { origin }) (g : Grid) :
    g ∈ lattice hp e ↔ hp.monodromy (gridEquiv.symm g).asHom e = e := by
  rw [lattice, Subgroup.mem_map_equiv]; exact hp.mem_range_mapOfEq_iff_monodromy_eq ..

lemma lattice_model_at (H : Subgroup Grid) [H.FiniteIndex] (g : Grid) :
    lattice (covering H) (markAt H g) = H.comap (MulAut.conj g) := by
  ext k
  rw [mapped_mem, Subtype.ext_iff, monodromy_model, gridEquiv.apply_symm_apply]
  change point H ((g * k⁻¹) • (0 : Plane)) = point H (g • (0 : Plane)) ↔ g * k * g⁻¹ ∈ H
  rw [point_eq]; convert (H.inv_mem_iff (x := g * k * g⁻¹)) using 2; group

lemma lattice_model (c : Code) :
    lattice (covering (subgroup c)) (markAt (subgroup c) 1) = subgroup c := by
  rw [lattice_model_at]; ext k; change 1 * k * 1⁻¹ ∈ subgroup c ↔ k ∈ subgroup c; simp

lemma lattice_index [PathConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' { origin }) :
    (lattice hp e).index = Nat.card (p ⁻¹' { origin }) := by
  let R :=
    (FundamentalGroup.mapOfEq (⟨p, hp.continuous⟩ : C(E, Bottle)) (x := e.val) (y := origin)
        e.property).range
  change (R.map gridEquiv.toMonoidHom).index = _
  calc
    _ = R.index := Subgroup.index_map_equiv R gridEquiv
    _ = _ := (hp.natCard_fiber_eq_index e).symm

private lemma compare_ports {F : Type*} [TopologicalSpace F] {q : F → Bottle}
    [PathConnectedSpace E] [PathConnectedSpace F] (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) (e : p ⁻¹' { origin }) (f : q ⁻¹' { origin }) :
    (∃ U : E ≃ₜ F, U e = f.val ∧ q ∘ U = p) ↔ lattice hp e = lattice hq f := by
  rw [hp.exists_based_homeomorph_iff_range_eq hq]
  exact gridEquiv.mapSubgroup.injective.eq_iff.symm

def BasedModel (p : E → Bottle) (e : p ⁻¹' { origin }) (c : Code) :=
  ∃ U : E ≃ₜ Space (subgroup c),
    U e = (markAt (subgroup c) 1).val ∧ (projection (subgroup c)) ∘ U = p

theorem based_iff [PathConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' { origin })
    (c : Code) : BasedModel p e c ↔ lattice hp e = subgroup c :=
  (compare_ports hp (covering _) e (markAt _ 1)).trans (by rw [lattice_model])

/-- **Marked connected finite covers of the Klein bottle are classified by generator triples.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation.
Fix the image of the plane origin in $K$. Every connected covering with a chosen point over
that origin and a finite fiber there is isomorphic, over the identity of $K$ and preserving
the chosen sheet, to the model for exactly one triple $(d,m,r)$, marked at the image of the
plane origin upstairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
theorem classify [ConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' { origin })
    [Finite (p ⁻¹' { origin })] : ∃! c, BasedModel p e c := by
  have : LocallyPathConnectedSpace E := hp.locallyPathConnectedSpace
  have : PathConnectedSpace E :=
    (pathConnectedSpace_iff_connectedSpace (X := E)).mpr inferInstance
  have : Nonempty (p ⁻¹' { origin }) := ⟨e⟩
  have : (lattice hp e).FiniteIndex := ⟨(lattice_index hp e) ▸ Nat.card_pos.ne'⟩
  obtain ⟨c, h⟩ := exists_code (lattice hp e)
  exact
    ⟨c, (based_iff hp e c).mpr h.symm, fun d hd ↦
      injective (((based_iff hp e d).mp hd).symm.trans h.symm)⟩

def Equivalent (c d : Code) :=
  ∃ U : Space (subgroup c) ≃ₜ Space (subgroup d),
    projection (subgroup d) ∘ U = projection (subgroup c)

/-- **Forgetting the mark identifies twists by a parity-dependent congruence.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation.
Two such covers are isomorphic over the identity of $K$ without a chosen sheet if and only if
their $d$ and $m$ agree and their twists $r,s$ satisfy the following congruence. At even
height $s\equiv r$ or $-r\pmod d$; at odd height $s\equiv r\pmod{\gcd(d,2)}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
theorem equivalent_iff (c d : Code) : Equivalent c d ↔ SameClass c d := by
  rw [← conjugate_iff]; let p := projection (subgroup c); let q := projection (subgroup d)
  let e := markAt (subgroup c) 1
  have key (g : Grid) :
    (∃ U : Space (subgroup c) ≃ₜ Space (subgroup d),
        U e = (markAt (subgroup d) g).val ∧ q ∘ U = p) ↔
      (subgroup c).map (MulAut.conj g) = subgroup d :=
    by
    rw [compare_ports (covering _) (covering _), lattice_model, lattice_model_at]
    rw [Subgroup.comap_equiv_eq_map_symm]
    exact eq_comm.trans (Subgroup.map_symm_eq_iff_map_eq (subgroup c))
  constructor
  · rintro ⟨U, hu⟩; let a : q ⁻¹' { origin } := ⟨U e, (congrFun hu e).trans e.property⟩
    obtain ⟨g, hg⟩ := fiber_all _ a
    exact ⟨g, (key g).mp ⟨U, (congrArg Subtype.val hg).symm, hu⟩⟩
  · rintro ⟨g, hg⟩; obtain ⟨U, _, hu⟩ := (key g).mpr hg; exact ⟨U, hu⟩

theorem degree (c : Code) :
    Nat.card (projection (subgroup c) ⁻¹' { origin }) = c.d.val * c.m.val := by
  rw [← lattice_index (covering _) (markAt (subgroup c) 1), lattice_model, index]

/-! ## Coordinate charts for the two possible total spaces -/

private def shear (c : Code) (t : ℝ) : ℝ :=
  if c.m.val % 2 = 0 then c.r.val * t else c.r.val / 2

private def chart (c : Code) : Plane ≃ₜ Plane where
  toFun z := ((c.d.val : ℝ) * z.1 + shear c z.2, (c.m.val : ℝ) * z.2)
  invFun z := ((z.1 - shear c (z.2 / c.m.val)) / c.d.val, z.2 / c.m.val)
  left_inv
    z := by
    have hd : (c.d.val : ℝ) ≠ 0 := by positivity
    have hm : (c.m.val : ℝ) ≠ 0 := by positivity
    ext <;> dsimp only <;> field_simp; simp
  right_inv
    z := by
    have hd : (c.d.val : ℝ) ≠ 0 := by positivity
    have hm : (c.m.val : ℝ) ≠ 0 := by positivity
    ext <;> dsimp only <;> field_simp; ring
  continuous_toFun := by unfold shear; split <;> fun_prop
  continuous_invFun := by unfold shear; split <;> fun_prop

private def shiftBy (b : ℤ) (z : Plane) : Plane :=
  (z.1, (b : ℝ) + z.2)

private lemma transport_power {A : Type*} [Group A] [MulAction A Plane] (c : Code) (a : A)
    (h : ∀ z, step c • chart c z = chart c (a • z)) (k : ℤ) (z : Plane) :
    (step c) ^ k • chart c z = chart c (a ^ k • z) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih => rw [zpow_add_one, zpow_add_one, mul_smul, mul_smul, h, ih]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, mul_smul, mul_smul,
      show (step c)⁻¹ • chart c z = chart c (a⁻¹ • z) by
        rw [← smul_left_cancel_iff (step c), smul_inv_smul, h, smul_inv_smul],
      ih]

private lemma horiz_chart (c : Code) (a : ℤ) (z : Plane) :
    hor (c.d.val * a) • chart c z = chart c ((a : ℝ) + z.1, z.2) := by
  rw [motion_apply]
  simp [x, y, sign, chart]; ring

@[instance_reducible]
private def shifts : MulAction Z Plane where
  smul b z := shiftBy b.toAdd z
  one_smul z := by change (z.1, (↑(0 : ℤ) : ℝ) + z.2) = z; simp
  mul_smul g h z := by
    change (z.1, ↑(g.toAdd + h.toAdd) + z.2) = (z.1, ↑g.toAdd + (↑h.toAdd + z.2))
    push_cast; congr 1; ring

private lemma even_word (c : Code) (h : c.m.val % 2 = 0) (a b : ℤ) (z : Plane) :
    word c a b • chart c z = chart c ((a : ℝ) + z.1, (b : ℝ) + z.2) := by
  let _ := shifts; let t : Z := .ofAdd 1
  have hs : sign (c.m.val : ℤ) = 1 := ite_eq_left (by exact_mod_cast h)
  have step_eq (v : Plane) : step c • chart c v = chart c (t • v) := by
    rw [motion_apply]
    change ((c.r.val : ℝ) + (↑(sign c.m.val) : ℝ) * _, (c.m.val : ℝ) + _) = _; rw [hs]
    change
      ((c.r.val : ℝ) + (↑(1 : ℤ) : ℝ) * _, (c.m.val : ℝ) + _) =
        chart c (v.1, (↑(1 : ℤ) : ℝ) + v.2)
    simp [chart, shear, h]; constructor <;> ring
  rw [word, mul_smul, transport_power c t step_eq, horiz_chart]
  change chart c ((a : ℝ) + z.1, (↑(b • (1 : ℤ)) : ℝ) + z.2) = _; simp

private lemma odd_word (c : Code) (h : c.m.val % 2 ≠ 0) (a b : ℤ) (z : Plane) :
    word c a b • chart c z = chart c (pair a b • z) := by
  let t := pair 0 1
  have hs : sign (c.m.val : ℤ) = -1 := ite_eq_right (by exact_mod_cast h)
  have step_eq (v : Plane) : step c • chart c v = chart c (t • v) := by
    rw [motion_apply]
    change ((c.r.val : ℝ) + (↑(sign c.m.val) : ℝ) * _, (c.m.val : ℝ) + _) = _; rw [hs]
    simp [chart, shear, h, t, motion_apply, x, y, sign]; constructor <;> ring
  have tp : t ^ b = pair 0 b := by
    change
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : Grid) ^ b =
        SemidirectProduct.inr (Multiplicative.ofAdd b)
    rw [← map_zpow]; apply congrArg SemidirectProduct.inr
    apply Multiplicative.toAdd.injective; change b • (1 : ℤ) = b; simp
  rw [word, mul_smul, transport_power c t step_eq, tp, horiz_chart]
  apply congrArg (chart c); simp [motion_apply, x, y, pair]

private def torusQ : C(Plane, UnitAddCircle × UnitAddCircle) :=
  ⟨Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle),
    (AddCircle.continuous_mk' _).prodMap (AddCircle.continuous_mk' _)⟩

private lemma quotientTorus : IsQuotientMap torusQ :=
  (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

private lemma torusRel (u v : Plane) :
    torusQ u = torusQ v ↔ ∃ a b : ℤ, u = ((a : ℝ) + v.1, (b : ℝ) + v.2) := by
  have axis (u v : ℝ) : (↑u : UnitAddCircle) = ↑v ↔ ∃ a : ℤ, u = (a : ℝ) + v :=
    by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; constructor
    · rintro ⟨a, h⟩; exact ⟨a, by simp only [zsmul_eq_mul, mul_one] at h; linarith⟩
    · rintro ⟨a, h⟩; exact ⟨a, by simp only [zsmul_eq_mul, mul_one]; linarith⟩
  constructor
  · intro h; obtain ⟨a, ha⟩ := (axis ..).mp (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := (axis ..).mp (congrArg Prod.snd h); exact ⟨a, b, Prod.ext ha hb⟩
  · rintro ⟨a, b, h⟩
    exact
      Prod.ext ((axis ..).mpr ⟨a, congrArg Prod.fst h⟩)
        ((axis ..).mpr ⟨b, congrArg Prod.snd h⟩)

private def quotientIso {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(A, C)) (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x y, f x = f y ↔ g x = g y) : B ≃ₜ C := by
  let F := hf.lift g (fun {x y} e ↦ (h x y).mp e)
  let G := hg.lift f (fun {x y} e ↦ (h x y).mpr e)
  have hF (x : A) : F (f x) = g x :=
    DFunLike.congr_fun (hf.lift_comp g (fun {x y} e ↦ (h x y).mp e)) x
  have hG (x : A) : G (g x) = f x :=
    DFunLike.congr_fun (hg.lift_comp f (fun {x y} e ↦ (h x y).mpr e)) x
  exact
    ⟨⟨F, G, fun z ↦ by obtain ⟨x, rfl⟩ := hf.surjective z; rw [hF, hG], fun z ↦ by
        obtain ⟨x, rfl⟩ := hg.surjective z; rw [hG, hF]⟩,
      F.continuous, G.continuous⟩

private lemma quotientIso_apply {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(A, C)) (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x y, f x = f y ↔ g x = g y) (z : A) :
    quotientIso f g hf hg h (f z) = g z :=
  DFunLike.congr_fun (hf.lift_comp g (fun {x y} e ↦ (h x y).mp e)) z

private def planeChart (c : Code) : C(Plane, Space (subgroup c)) :=
  ⟨point (subgroup c) ∘ chart c, (subCover _).continuous.comp (chart c).continuous⟩

private lemma chartQ (c : Code) : IsQuotientMap (planeChart c) :=
  (subCover (subgroup c)).toIsQuotientMap.comp (chart c).isQuotientMap

private lemma chartRel (c : Code) (u v : Plane) :
    planeChart c u = planeChart c v ↔ ∃ a b, chart c u = word c a b • chart c v := by
  change point _ _ = point _ _ ↔ _; rw [(subCover _).apply_eq_iff_mem_orbit]; constructor
  · rintro ⟨⟨_, a, b, rfl⟩, h⟩; exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, h⟩; exact ⟨⟨word c a b, a, b, rfl⟩, h.symm⟩

def torusSource (c : Code) (h : c.m.val % 2 = 0) :
    Space (subgroup c) ≃ₜ UnitAddCircle × UnitAddCircle :=
  quotientIso _ _ (chartQ c) quotientTorus fun u v ↦ by
    simp only [chartRel, torusRel, even_word c h, (chart c).injective.eq_iff]

def kleinSource (c : Code) (h : c.m.val % 2 ≠ 0) : Space (subgroup c) ≃ₜ Bottle :=
  quotientIso _ ⟨topPoint, gridCover.continuous⟩ (chartQ c) gridCover.toIsQuotientMap
    fun u v ↦ by
    change planeChart c u = planeChart c v ↔ topPoint u = topPoint v
    rw [chartRel, gridCover.apply_eq_iff_mem_orbit]
    simp only [odd_word c h, (chart c).injective.eq_iff]; constructor
    · rintro ⟨a, b, e⟩; exact ⟨pair a b, e.symm⟩
    · rintro ⟨g, e⟩; exact ⟨x g, y g, e.symm⟩

/-! ## Counting the quotient of fixed-degree models -/

@[expose] def width (d m : ℕ) :=
  if m % 2 = 0 then d / 2 + 1 else d.gcd 2

private def foldR (d m r : ℕ) :=
  if m % 2 = 0 then min r (d - r) else r % (d.gcd 2)

private lemma evenFold (d : ℕ+) (r s : Fin d) :
    ((r.val : ℤ) ≡ s.val [ZMOD d.val] ∨ -(r.val : ℤ) ≡ s.val [ZMOD d.val]) ↔
      min r.val (d.val - r.val) = min s.val (d.val - s.val) := by
  have hr := r.isLt; have hs := s.isLt; have hd := d.property
  have h₁ : (r.val : ℤ) % (d.val : ℤ) = r.val :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
  have h₂ : (s.val : ℤ) % (d.val : ℤ) = s.val :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs)
  change ((_ % _ = _ % _) ∨ (_ % _ = _ % _)) ↔ _
  rw [Int.neg_emod, h₁, h₂, Int.natAbs_natCast]; split
  · rename_i h; have e := Int.emod_eq_zero_of_dvd h; rw [h₁] at e; omega
  · omega

private lemma folded (c e : Code) :
    SameClass c e ↔
      (c.d.val, c.m.val, foldR c.d.val c.m.val c.r.val) =
        (e.d.val, e.m.val, foldR e.d.val e.m.val e.r.val) := by
  rcases c with ⟨d, m, r⟩; rcases e with ⟨D, M, s⟩
  by_cases hd : d = D <;> by_cases hm : m = M
  all_goals
    try
      exact
        ⟨fun h ↦ False.elim (hd h.1), fun h ↦
          False.elim (hd (Subtype.ext (congrArg Prod.fst h)))⟩
  all_goals
    try
      exact
        ⟨fun h ↦ False.elim (hm h.2.1), fun h ↦
          False.elim (hm (Subtype.ext (congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) h)))⟩
  subst D; subst M; simp only [SameClass, true_and, Prod.mk.injEq, foldR]; split
  · exact evenFold ..
  · exact Int.modEq_iff_dvd.symm.trans Int.natCast_modEq_iff

private lemma width_le (d m : ℕ) (hd : 0 < d) : width d m ≤ d := by
  unfold width; split
  · omega
  · exact Nat.gcd_le_left _ hd

private lemma fold_lt (d m r : ℕ) (h : r < d) : foldR d m r < width d m := by
  unfold foldR width; split
  · omega
  · exact Nat.mod_lt _ (Nat.gcd_pos_of_pos_right _ (by decide))

private lemma fold_fixed (d m r : ℕ) (h : r < width d m) : foldR d m r = r := by
  unfold width at h; unfold foldR; split at h <;> simp_all [Nat.mod_eq_of_lt]; omega

abbrev AtDegree (N : ℕ+) :=
  { c : Code // c.d.val * c.m.val = N.val }

private abbrev Factors (N : ℕ+) :=
  { v : ℕ × ℕ // v ∈ N.val.divisorsAntidiagonal }

private def factors (N : ℕ+) (c : AtDegree N) : Factors N :=
  ⟨(c.val.d.val, c.val.m.val), Nat.mem_divisorsAntidiagonal.mpr ⟨c.property, N.ne_zero⟩⟩

private lemma factor_pos (N : ℕ+) (f : Factors N) : 0 < f.val.1 ∧ 0 < f.val.2 := by
  rcases Nat.mem_divisorsAntidiagonal.mp f.property with ⟨h, hn⟩
  exact
    ⟨Nat.pos_of_ne_zero (fun e ↦ hn (by simpa [e] using h.symm)),
      Nat.pos_of_ne_zero (fun e ↦ hn (by simpa [e] using h.symm))⟩

private def makeRow (N : ℕ+) (f : Factors N) (r : Fin f.val.1) : AtDegree N :=
  ⟨⟨⟨_, (factor_pos ..).1⟩, ⟨_, (factor_pos ..).2⟩, r⟩,
    (Nat.mem_divisorsAntidiagonal.mp f.property).1⟩

private def basedRows (N : ℕ+) : AtDegree N ≃ (Σ f : Factors N, Fin f.val.1) where
  toFun c := ⟨factors N c, c.val.r⟩
  invFun z := makeRow N z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev Rows (N : ℕ+) :=
  Σ f : Factors N, Fin (width f.val.1 f.val.2)

private def row (N : ℕ+) (c : AtDegree N) : Rows N :=
  ⟨factors N c, ⟨foldR c.val.d.val c.val.m.val c.val.r.val, fold_lt _ _ _ c.val.r.isLt⟩⟩

private def readRow (N : ℕ+) (v : Rows N) : AtDegree N :=
  makeRow N v.1 ⟨v.2.val, lt_of_lt_of_le v.2.isLt (width_le _ _ (factor_pos N v.1).1)⟩

private lemma row_read (N : ℕ+) (v : Rows N) : row N (readRow N v) = v := by
  rcases v with ⟨f, r⟩; refine Sigma.ext (by rfl) ?_; apply heq_of_eq; apply Fin.ext
  exact fold_fixed _ _ _ r.isLt

private lemma row_eq (N : ℕ+) (c e : AtDegree N) :
    row N c = row N e ↔ Equivalent c.val e.val := by
  rw [equivalent_iff, folded]; constructor
  · intro h; exact congrArg (fun z : Rows N ↦ (z.1.val.1, z.1.val.2, z.2.val)) h
  · intro h
    have hd : c.val.d.val = e.val.d.val := congrArg Prod.fst h
    have hm : c.val.m.val = e.val.m.val := congrArg (fun z : ℕ × ℕ × ℕ ↦ z.2.1) h
    have hr := congrArg (fun z : ℕ × ℕ × ℕ ↦ z.2.2) h
    refine Sigma.ext (Subtype.ext (Prod.ext hd hm)) ?_
    exact (Fin.heq_ext_iff (congrArg₂ width hd hm)).mpr hr

def overSetoid (N : ℕ+) : Setoid (AtDegree N) where
  r c d := Equivalent c.val d.val
  iseqv :=
    ⟨fun c ↦ (row_eq N c c).mp rfl, fun {c d} h ↦
      (row_eq N d c).mp ((row_eq N c d).mpr h).symm, fun {a b c} h k ↦
      (row_eq N a c).mp (((row_eq N a b).mpr h).trans ((row_eq N b c).mpr k))⟩

abbrev Unmarked (N : ℕ+) :=
  Quotient (overSetoid N)

theorem class_eq (N : ℕ+) (c e : AtDegree N) :
    (Quotient.mk _ c : Unmarked N) = Quotient.mk _ e ↔ Equivalent c.val e.val :=
  Quotient.eq

private def unmarkedRows (N : ℕ+) : Unmarked N ≃ Rows N where
  toFun := Quotient.lift (row N) (fun c d h ↦ (row_eq N c d).mpr h)
  invFun r := Quotient.mk _ (readRow N r)
  left_inv := by rintro ⟨c⟩; exact Quotient.sound ((row_eq N _ _).mp (row_read N (row N c)))
  right_inv := row_read N

/-- **The number of based Klein bottle covers of degree N is the divisor sum.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation.
For every positive integer $N$, the number of marked classes of connected degree-$N$ covers of
$K$ is $\sum_{dm=N}d$, over ordered pairs of positive factors.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
theorem based_count (N : ℕ+) :
    Nat.card (AtDegree N) = ∑ p ∈ N.val.divisorsAntidiagonal, p.1 := by
  rw [Nat.card_congr (basedRows N), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Factors, Finset.sum_attach]

/-- **Counting unmarked Klein bottle covers uses folded residues or parity residues.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation.
For every positive integer $N$, the number of connected degree-$N$ covers up to unmarked
isomorphism over the identity of $K$ is a sum over $dm=N$. Its summand is $\lfloor
d/2\rfloor+1$ at even height and $\gcd(d,2)$ at odd height.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
theorem unbased_count (N : ℕ+) :
    Nat.card (Unmarked N) = ∑ p ∈ N.val.divisorsAntidiagonal, width p.1 p.2 := by
  rw [Nat.card_congr (unmarkedRows N), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Factors, Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun p : ℕ × ℕ ↦ width p.1 p.2)

def classHeight (N : ℕ+) (q : Unmarked N) :=
  ((unmarkedRows N) q).1.val.2

lemma classHeight_mk (N : ℕ+) (c : AtDegree N) :
    classHeight N (Quotient.mk _ c) = c.val.m.val := by rfl

private def select (N : ℕ+) (P : ℕ → Prop) [DecidablePred P] :
    { q : Unmarked N // P (classHeight N q) } ≃
      (Σ f : { v : ℕ × ℕ // v ∈ N.val.divisorsAntidiagonal.filter (fun p ↦ P p.2) },
        Fin (width f.val.1 f.val.2)) := by
  let e :=
    (unmarkedRows N).subtypeEquiv (q := fun v ↦ P v.1.val.2) (p := fun z ↦
      P (classHeight N z)) (fun _ ↦ Iff.rfl)
  apply e.trans
  exact
    { toFun := fun ⟨⟨f, r⟩, h⟩ ↦ ⟨⟨f.val, Finset.mem_filter.mpr ⟨f.property, h⟩⟩, r⟩
      invFun := fun ⟨f, r⟩ ↦
        ⟨⟨⟨f.val, (Finset.mem_filter.mp f.property).1⟩, r⟩,
          (Finset.mem_filter.mp f.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem height_count (N : ℕ+) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card { q : Unmarked N // P (classHeight N q) } =
      ∑ f ∈ N.val.divisorsAntidiagonal.filter (fun p ↦ P p.2), width f.1 f.2 :=
  by
  rw [Nat.card_congr (select N P), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun p : ℕ × ℕ ↦ width p.1 p.2)

/-! ## Deck transitivity and the source-type test -/

def Regular (c : Code) :=
  ∀ u v : Space (subgroup c),
    projection (subgroup c) u = projection (subgroup c) v →
      ∃ h : deck (projection (subgroup c)), h • u = v

/-- **Normality of a finite Klein bottle cover is detected by its periods and twist.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation.
Deck transformations of this cover act transitively on every fiber exactly when $d\mid2r$ for
even $m$, or $d\mid2$ for odd $m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
theorem regular_iff (c : Code) :
    Regular c ↔
      (if c.m.val % 2 = 0 then (c.d.val : ℤ) ∣ 2 * c.r.val else (c.d.val : ℤ) ∣ 2) := by
  let H := subgroup c; let e := markAt H 1; let hp := covering H; let p := projection H
  let R :=
    (FundamentalGroup.mapOfEq (⟨p, hp.continuous⟩ : C(Space H, Bottle)) (x := e.val) (y :=
        origin) e.property).range
  have : LocallyPathConnectedSpace (Space H) := hp.locallyPathConnectedSpace
  have im : R.map gridEquiv.toMonoidHom = H := lattice_model c
  change (∀ u v : Space H, p u = p v → ∃ h : deck p, h • u = v) ↔ _
  rw [hp.forall_exists_deck_smul_eq_iff_normal e, ← normal_iff]; change R.Normal ↔ H.Normal
  constructor
  · intro h; rw [← im]; exact h.map _ gridEquiv.surjective
  · intro h
    have eq : H.map gridEquiv.symm.toMonoidHom = R :=
      (Subgroup.map_symm_eq_iff_map_eq R (e := gridEquiv)).mpr im
    rw [← eq]; exact h.map _ gridEquiv.symm.surjective

lemma model_based_iff (c e : Code) :
    BasedModel (projection (subgroup c)) (markAt (subgroup c) 1) e ↔ c = e := by
  rw [based_iff (covering (subgroup c)), lattice_model, injective.eq_iff]

lemma project_origin (H : Subgroup Grid) : projection H (point H 0) = origin := by rfl

lemma project_at (H : Subgroup Grid) (v : Plane) : projection H (point H v) = topPoint v :=
  by rfl

lemma grid_point (a b : ℤ) (v : Plane) :
    topPoint (((a : ℝ) + (if b % 2 = 0 then (1 : ℝ) else -1) * v.1), (b : ℝ) + v.2) =
      topPoint v :=
  by
  convert gridCover.map_smul (pair a b) (e := v) using 2; rw [motion_apply]
  simp [x, y, sign, ite_mul]

lemma torus_point (c : Code) (h : c.m.val % 2 = 0) (z : Plane) :
    torusSource c h
        (point (subgroup c) ((c.d.val : ℝ) * z.1 + c.r.val * z.2, (c.m.val : ℝ) * z.2)) =
      ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) := by
  have eq : chart c z = ((c.d.val : ℝ) * z.1 + c.r.val * z.2, (c.m.val : ℝ) * z.2) := by
    simp [chart, shear, h]
  rw [← eq]; exact quotientIso_apply (planeChart c) torusQ _ _ _ z

/-- **Odd-height covers have explicit Klein bottle source coordinates.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation. If
$m$ is odd, the homeomorphism from the subgroup quotient $\mathbb R^2/H$ to the full glide
quotient $K$ sends the class of $(du+r/2,mv)$ to the class of $(u,v)$. This identifies the
total spaces; it is not the covering projection and need not send the standard marked origin
to the standard marked origin.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
lemma klein_point (c : Code) (h : c.m.val % 2 ≠ 0) (z : Plane) :
    kleinSource c h
        (point (subgroup c)
          ((c.d.val : ℝ) * z.1 + (c.r.val : ℝ) / 2, (c.m.val : ℝ) * z.2)) =
      topPoint z := by
  have eq : chart c z = ((c.d.val : ℝ) * z.1 + (c.r.val : ℝ) / 2, (c.m.val : ℝ) * z.2) := by
    simp [chart, shear, h]
  rw [← eq]
  exact
    quotientIso_apply (planeChart c) (⟨topPoint, gridCover.continuous⟩ : C(Plane, Bottle)) _
      _ _ z

private lemma torus_comm (z : UnitAddCircle × UnitAddCircle) (a b : FundamentalGroup _ z) :
    a * b = b * a := by
  rcases z with ⟨u, v⟩
  have eq (f : C(UnitAddCircle × UnitAddCircle, UnitAddCircle)) :
    FundamentalGroup.map f (u, v) (a * b) = FundamentalGroup.map f (u, v) (b * a) := by
    apply (AddCircle.windingNumberIso _).injective
    rw [map_mul, map_mul, map_mul, map_mul, mul_comm]
  apply CategoryTheory.End.ext
  rw [← Path.Homotopic.prod_projLeft_projRight (a * b).asHom, ←
    Path.Homotopic.prod_projLeft_projRight (b * a).asHom]
  exact
    congrArg₂ Path.Homotopic.prod (congrArg CategoryTheory.End.asHom (eq .fst))
      (congrArg CategoryTheory.End.asHom (eq .snd))

theorem not_torus : ¬Nonempty (Bottle ≃ₜ UnitAddCircle × UnitAddCircle) := by
  rintro ⟨h⟩
  let e := gridEquiv.symm.trans (FundamentalGroup.mulEquivOfHomeomorphAt h origin _ rfl)
  have eq : pair 1 0 * pair 0 1 = pair 0 1 * pair 1 0 :=
    e.injective (by rw [map_mul, map_mul]; exact torus_comm ..)
  have horEq := congrArg x eq; rw [xm, xm] at horEq
  change (1 : ℤ) + 1 * 0 = 0 + (-1) * 1 at horEq; omega

/-- **A connected finite Klein bottle covering has torus source exactly at even height.**

Let $G$ act on $\mathbb R^2$ by $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ for $a,b\in\mathbb Z$.
Write $K=\mathbb R^2/G$. For $d,m>0$ and $0\le r<d$, let $H$ be generated by $(d,0)$ and
$(r,m)$. The model cover is $\mathbb R^2/H\to K$. Its height $m$ is the least positive second
coordinate of an element of $H$, not necessarily the period of a pure vertical translation.
The total space $\mathbb R^2/H$ is homeomorphic to the ordinary two-torus exactly when $m$ is
even. At odd height it is homeomorphic to the Klein bottle instead.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
theorem torus_iff (c : Code) :
    Nonempty (Space (subgroup c) ≃ₜ UnitAddCircle × UnitAddCircle) ↔ c.m.val % 2 = 0 := by
  constructor
  · rintro ⟨U⟩; by_contra hn; exact not_torus ⟨(kleinSource c hn).symm.trans U⟩
  · exact fun h ↦ ⟨torusSource c h⟩

theorem klein_iff (c : Code) : Nonempty (Space (subgroup c) ≃ₜ Bottle) ↔ c.m.val % 2 ≠ 0 := by
  constructor
  · rintro ⟨U⟩ h; exact not_torus ⟨U.symm.trans (torusSource c h)⟩
  · exact fun h ↦ ⟨kleinSource c h⟩

theorem subgroup_eq (c : Code) :
    subgroup c =
      Subgroup.closure {pair (c.d.val : ℤ) 0, pair (c.r.val : ℤ) (c.m.val : ℤ)} := by
  apply le_antisymm
  · apply (le_iff ..).mpr
    constructor <;> apply Subgroup.subset_closure <;> simp [step, hor]
  · rw [Subgroup.closure_le]; intro g hg; rcases hg with h | h
    · exact h ▸ (memHor c _).mpr (dvd_refl _)
    · exact (mem_singleton_iff.mp h) ▸ memStep c

/-- **Finite-index subgroups of the Klein bottle group have unique glide parameters.**

Let $G$ be the group of integral motions $(a,b)\cdot(u,v)=(a+(-1)^b u,b+v)$ of the plane. Each
finite-index subgroup of $G$ has a unique generating pair $(d,0),(r,m)$ with integers $d,m>0$
and $0\le r<d$. Its horizontal translations are exactly $(dj,0)$ for $j\in\mathbb Z$, and its
second coordinates form $m\mathbb Z$. The elements with least positive second coordinate have
the form $(r+dj,m)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Example 1.42, p. 74, for the glide grid; pp. 67–71 for the
covering-subgroup correspondence. The finite classification is derived here. -/
def subgroupEquiv : Code ≃ { H : Subgroup Grid // H.FiniteIndex } :=
  Equiv.ofBijective (fun c ↦ ⟨subgroup c, finiteIndex c⟩)
    ⟨fun _ _ h ↦ injective (congrArg Subtype.val h), by
      rintro ⟨H, hH⟩
      have : H.FiniteIndex := hH; obtain ⟨c, hc⟩ := exists_code H
      exact ⟨c, Subtype.ext hc⟩⟩

private instance bottlePC : PathConnectedSpace Bottle :=
  gridCover.surjective.pathConnectedSpace gridCover.continuous

lemma all_fibers (c : Code) (z : Bottle) :
    Nat.card (projection (subgroup c) ⁻¹' { z }) = c.d.val * c.m.val := by
  rw [← degree c]
  exact congrArg Cardinal.toNat ((covering _).cardinalMk_fiber_eq z origin)

theorem exists_unmarked_model [ConnectedSpace E] (hp : IsCoveringMap p)
    [Finite (p ⁻¹' { origin })] :
    ∃ c, ∃ U : E ≃ₜ Space (subgroup c), projection (subgroup c) ∘ U = p := by
  obtain ⟨u, hu⟩ := hp.surjective origin; obtain ⟨c, ⟨U, _, h⟩, _⟩ := classify hp ⟨u, hu⟩
  exact ⟨c, U, h⟩

end KleinSheets
