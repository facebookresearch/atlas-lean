/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusion
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderStrata
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Chinese remainder comparison of scalar infinitesimal orders

The native Chinese remainder isomorphism for two coprime moduli restricts to the scalar
order equalizers in `Type`. The resulting isomorphisms commute with order inclusions.
For distinct prime-power moduli the two factor thresholds together decide invertibility.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimals

local notation "D" => higherInfinitesimals
local notation "coord" => higherInfinitesimals.ι

private theorem typePow {T S : Type} [Ring S] [RingObj (C := Type) S]
    (hm : ∀ a b : S, μ[S] (a, b) = a * b) (f : T ⟶ S) (k : ℕ) (x : T) :
    (f ^ (k + 1)) x = (f x) ^ (k + 1) := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ, Hom.mul_def]
    change μ[S] ((f ^ (k + 1)) x, f x) = _
    exact (hm _ _).trans ((congrArg (· * f x) ih).trans (pow_succ (f x) (k + 1)).symm)

private def typeDiskEquiv {S : Type} [Ring S] [RingObj (C := Type) S]
    (hm : ∀ a b : S, μ[S] (a, b) = a * b) (hz : ∀ a : S, (0 : S ⟶ S) a = 0) (k : ℕ) :
    D S k ≃ {a : S // a ^ (k + 1) = 0} :=
  (Types.equalizerIso ((𝟙 S : S ⟶ S) ^ (k + 1)) 0).toEquiv.trans
    (Equiv.subtypeEquivRight fun a ↦ by rw [typePow hm, hz]; rfl)

private theorem typeDiskEquiv_val {S : Type} [Ring S] [RingObj (C := Type) S]
    (hm : ∀ a b : S, μ[S] (a, b) = a * b) (hz : ∀ a : S, (0 : S ⟶ S) a = 0)
    (k : ℕ) (x : D S k) : (typeDiskEquiv hm hz k x).val = coord S k x := by
  let f : S ⟶ S := (𝟙 S : S ⟶ S) ^ (k + 1)
  have he := ConcreteCategory.congr_hom (Types.equalizerIso_hom_comp_subtype f 0) x
  exact he

private theorem typeDiskEquiv_symm_val {S : Type} [Ring S] [RingObj (C := Type) S]
    (hm : ∀ a b : S, μ[S] (a, b) = a * b) (hz : ∀ a : S, (0 : S ⟶ S) a = 0)
    (k : ℕ) (x : {a : S // a ^ (k + 1) = 0}) : coord S k ((typeDiskEquiv hm hz k).symm x) = x.val :=
  (typeDiskEquiv_val hm hz k _).symm.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ x))

private def crtPowerEquiv {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    {a : ZMod (m * n) // a ^ (k + 1) = 0} ≃
      {a : ZMod m // a ^ (k + 1) = 0} × {b : ZMod n // b ^ (k + 1) = 0} :=
  ((ZMod.chineseRemainder h).toEquiv.subtypeEquiv (fun a ↦ by
    change a ^ (k + 1) = 0 ↔ (ZMod.chineseRemainder h a).1 ^ (k + 1) = 0 ∧
      (ZMod.chineseRemainder h a).2 ^ (k + 1) = 0
    rw [← (ZMod.chineseRemainder h).injective.eq_iff, map_pow, map_zero]
    exact Prod.ext_iff)).trans Equiv.subtypeProdEquivProd

section Compare

variable {m n : ℕ} [RingObj (C := Type) (ZMod (m * n))]
  [RingObj (C := Type) (ZMod m)] [RingObj (C := Type) (ZMod n)]
variable (hmn : ∀ a b : ZMod (m * n), μ[ZMod (m * n)] (a, b) = a * b)
  (hzn : ∀ a : ZMod (m * n), (0 : ZMod (m * n) ⟶ ZMod (m * n)) a = 0)
  (hm : ∀ a b : ZMod m, μ[ZMod m] (a, b) = a * b)
  (hz₁ : ∀ a : ZMod m, (0 : ZMod m ⟶ ZMod m) a = 0)
  (hn : ∀ a b : ZMod n, μ[ZMod n] (a, b) = a * b)
  (hz₂ : ∀ a : ZMod n, (0 : ZMod n ⟶ ZMod n) a = 0)

/-- The native CRT ring isomorphism identifies the order disk with the Cartesian product of
its two factor disks, using the ordinary multiplication and zero on each ring object. -/
@[no_expose] def crtOrderIso (h : m.Coprime n) (k : ℕ) :
    D (ZMod (m * n)) k ≅ (D (ZMod m) k × D (ZMod n) k : Type) :=
  ((typeDiskEquiv hmn hzn k).trans ((crtPowerEquiv h k).trans
    ((typeDiskEquiv hm hz₁ k).symm.prodCongr (typeDiskEquiv hn hz₂ k).symm))).toIso

/-- The forward comparison applies the actual CRT map to the coordinate. -/
theorem crtOrderIso_hom_coords (h : m.Coprime n) (k : ℕ) (x : D (ZMod (m * n)) k) :
    (coord (ZMod m) k ((crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).hom x).1,
      coord (ZMod n) k ((crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).hom x).2) =
      ZMod.chineseRemainder h (coord (ZMod (m * n)) k x) := by
  let y := crtPowerEquiv h k (typeDiskEquiv hmn hzn k x)
  change (coord (ZMod m) k ((typeDiskEquiv hm hz₁ k).symm y.1),
    coord (ZMod n) k ((typeDiskEquiv hn hz₂ k).symm y.2)) = _
  rw [typeDiskEquiv_symm_val, typeDiskEquiv_symm_val, ← typeDiskEquiv_val hmn hzn]
  rfl

/-- The inverse comparison applies the actual inverse CRT map to the pair of coordinates. -/
theorem crtOrderIso_inv_coord (h : m.Coprime n) (k : ℕ)
    (x : D (ZMod m) k × D (ZMod n) k) :
    coord (ZMod (m * n)) k ((crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).inv x) =
      (ZMod.chineseRemainder h).symm (coord (ZMod m) k x.1, coord (ZMod n) k x.2) := by
  apply (ZMod.chineseRemainder h).injective
  rw [RingEquiv.apply_symm_apply, ← crtOrderIso_hom_coords hmn hzn hm hz₁ hn hz₂ h k]
  have he := ConcreteCategory.congr_hom (crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).inv_hom_id x
  change (crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).hom
    ((crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).inv x) = x at he
  rw [he]

/-- The CRT comparisons commute with the actual order inclusion and the product of the two
actual factor inclusions. -/
theorem crtOrderIso_naturality (h : m.Coprime n) {k l : ℕ} (hkl : k ≤ l) :
    orderInclusion (ZMod (m * n)) hkl ≫ (crtOrderIso hmn hzn hm hz₁ hn hz₂ h l).hom =
      (crtOrderIso hmn hzn hm hz₁ hn hz₂ h k).hom ≫
        (↾Prod.map (orderInclusion (ZMod m) hkl) (orderInclusion (ZMod n) hkl)) := by
  apply ConcreteCategory.ext_apply
  intro x
  let ek := crtOrderIso hmn hzn hm hz₁ hn hz₂ h k
  have he := crtOrderIso_hom_coords hmn hzn hm hz₁ hn hz₂ h l
    (orderInclusion (ZMod (m * n)) hkl x)
  have hc := crtOrderIso_hom_coords hmn hzn hm hz₁ hn hz₂ h k x
  have hi := ConcreteCategory.congr_hom (orderInclusion_ι (ZMod (m * n)) hkl) x
  change coord (ZMod (m * n)) l (orderInclusion (ZMod (m * n)) hkl x) = _ at hi
  rw [hi, ← hc] at he
  change (crtOrderIso hmn hzn hm hz₁ hn hz₂ h l).hom
    (orderInclusion (ZMod (m * n)) hkl x) =
      (orderInclusion (ZMod m) hkl (ek.hom x).1, orderInclusion (ZMod n) hkl (ek.hom x).2)
  apply Prod.ext
  · apply (mono_iff_injective (coord (ZMod m) l)).1 inferInstance
    have hf := ConcreteCategory.congr_hom (orderInclusion_ι (ZMod m) hkl) (ek.hom x).1
    change coord (ZMod m) l (orderInclusion (ZMod m) hkl (ek.hom x).1) = _ at hf
    exact (congrArg (_root_.Prod.fst : ZMod m × ZMod n → ZMod m) he).trans hf.symm
  · apply (mono_iff_injective (coord (ZMod n) l)).1 inferInstance
    have hf := ConcreteCategory.congr_hom (orderInclusion_ι (ZMod n) hkl) (ek.hom x).2
    change coord (ZMod n) l (orderInclusion (ZMod n) hkl (ek.hom x).2) = _ at hf
    exact (congrArg (_root_.Prod.snd : ZMod m × ZMod n → ZMod n) he).trans hf.symm

include hmn hzn hm hz₁ hn hz₂ in
private theorem factor_surjectivity_iff (h : m.Coprime n) {k l : ℕ} (hkl : k ≤ l) :
    Function.Surjective (orderInclusion (ZMod (m * n)) hkl) ↔
      Function.Surjective (orderInclusion (ZMod m) hkl) ∧
      Function.Surjective (orderInclusion (ZMod n) hkl) := by
  let ek := crtOrderIso hmn hzn hm hz₁ hn hz₂ h k
  let el := crtOrderIso hmn hzn hm hz₁ hn hz₂ h l
  have he (x : D (ZMod (m * n)) k) : el.hom (orderInclusion (ZMod (m * n)) hkl x) =
      Prod.map (orderInclusion (ZMod m) hkl) (orderInclusion (ZMod n) hkl) (ek.hom x) :=
    congrArg (fun f : D (ZMod (m * n)) k ⟶ (D (ZMod m) l × D (ZMod n) l : Type) ↦ f x)
      (crtOrderIso_naturality hmn hzn hm hz₁ hn hz₂ h hkl)
  have hsₖ := (isIso_iff_bijective ek.hom).1 inferInstance
  have hsₗ := (isIso_iff_bijective el.hom).1 inferInstance
  constructor
  · intro hs
    have hp : Function.Surjective
        (Prod.map (orderInclusion (ZMod m) hkl) (orderInclusion (ZMod n) hkl)) := by
      intro y
      obtain ⟨z, hz⟩ := hsₗ.2 y
      obtain ⟨x, hx⟩ := hs z
      exact ⟨ek.hom x, (he x).symm.trans ((congrArg el.hom hx).trans hz)⟩
    let base : D (ZMod m) l × D (ZMod n) l :=
      ((typeDiskEquiv hm hz₁ l).symm ⟨0, zero_pow (Nat.succ_ne_zero l)⟩,
        (typeDiskEquiv hn hz₂ l).symm ⟨0, zero_pow (Nat.succ_ne_zero l)⟩)
    constructor
    · intro y
      obtain ⟨x, hx⟩ := hp (y, base.2)
      exact ⟨x.1, congrArg _root_.Prod.fst hx⟩
    · intro y
      obtain ⟨x, hx⟩ := hp (base.1, y)
      exact ⟨x.2, congrArg _root_.Prod.snd hx⟩
  · rintro ⟨h₁, h₂⟩ z
    obtain ⟨y, hy⟩ := (h₁.prodMap h₂) (el.hom z)
    obtain ⟨x, hx⟩ := hsₖ.2 y
    refine ⟨x, hsₗ.1 ?_⟩
    rw [he, hx]
    exact hy

end Compare

private theorem inclusion_iso_iff_surjective (m : ℕ) [RingObj (C := Type) (ZMod m)]
    {k l : ℕ} (hkl : k ≤ l) :
    IsIso (orderInclusion (ZMod m) hkl) ↔ Function.Surjective (orderInclusion (ZMod m) hkl) := by
  rw [isIso_iff_bijective]
  exact ⟨fun hb ↦ hb.2, fun hs ↦ ⟨(mono_iff_injective _).1 inferInstance, hs⟩⟩

/-- In a product of distinct prime powers, an order inclusion is invertible exactly when
neither of the two factor thresholds drops. -/
theorem isIso_crtOrderInclusion_iff {p q a b : ℕ}
    [RingObj (C := Type) (ZMod (p ^ a * q ^ b))]
    [RingObj (C := Type) (ZMod (p ^ a))] [RingObj (C := Type) (ZMod (q ^ b))]
    (hab : ∀ x y : ZMod (p ^ a * q ^ b), μ[ZMod (p ^ a * q ^ b)] (x, y) = x * y)
    (hz : ∀ x : ZMod (p ^ a * q ^ b), (0 : ZMod (p ^ a * q ^ b) ⟶ ZMod (p ^ a * q ^ b)) x = 0)
    (ha : ∀ x y : ZMod (p ^ a), μ[ZMod (p ^ a)] (x, y) = x * y)
    (hz₁ : ∀ x : ZMod (p ^ a), (0 : ZMod (p ^ a) ⟶ ZMod (p ^ a)) x = 0)
    (hb : ∀ x y : ZMod (q ^ b), μ[ZMod (q ^ b)] (x, y) = x * y)
    (hz₂ : ∀ x : ZMod (q ^ b), (0 : ZMod (q ^ b) ⟶ ZMod (q ^ b)) x = 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha₀ : 0 < a) (hb₀ : 0 < b)
    {k l : ℕ} (hkl : k ≤ l) :
    IsIso (orderInclusion (ZMod (p ^ a * q ^ b)) hkl) ↔
      a ⌈/⌉ (k + 1) = a ⌈/⌉ (l + 1) ∧ b ⌈/⌉ (k + 1) = b ⌈/⌉ (l + 1) := by
  rw [inclusion_iso_iff_surjective, factor_surjectivity_iff hab hz ha hz₁ hb hz₂
    (Nat.coprime_pow_primes a b hp hq hpq),
    ← inclusion_iso_iff_surjective (p ^ a) hkl,
    ← inclusion_iso_iff_surjective (q ^ b) hkl,
    isIso_orderInclusion_zmod_primePow_iff ha hz₁ hp ha₀,
    isIso_orderInclusion_zmod_primePow_iff hb hz₂ hq hb₀]

end CategoryTheory.higherInfinitesimals
