/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CongruentNumberRationalTorsion
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilRank
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.BaseChange
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic

/-!
# The five and seven congruent-number curves over the quadratic field of discriminant 140
-/

namespace WeierstrassCurve
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Module Submodule
open scoped TensorProduct
private abbrev cn (F : Type*) [Field F] (n : ℕ) : Affine F :=
  ⟨0, 0, 0, -(n : F) ^ 2, 0⟩

private lemma ns {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0) (x y : F)
    (eq : y ^ 2 = x ^ 3 - (n : F) ^ 2 * x) : (cn F n).Nonsingular x y := by
  have nz : (n : F) ≠ 0 := by exact_mod_cast hn
  have disc : (cn F n).Δ ≠ 0 := by simp [Δ, b₂, b₄, b₆, b₈, nz]
  apply (equation_iff_nonsingular_of_Δ_ne_zero disc).mp
  rw [equation_iff]; dsimp [cn]; linear_combination eq

private noncomputable abbrev p5 : (cn ℚ 5).Point :=
  .some (-4) 6 (ns (by decide) _ _ (by norm_num))

private noncomputable abbrev p7 : (cn ℚ 7).Point :=
  .some 25 120 (ns (by decide) _ _ (by norm_num))

private lemma infiniteP : ¬IsOfFinAddOrder p5 ∧ ¬IsOfFinAddOrder p7 := by
  constructor
  · intro h
    exact
      (by decide : (6 : ℚ) ≠ 0)
        ((isOfFinAddOrder_some_congruentNumberCurve_iff (n := 5) (by norm_num) _).mp h).1
  · intro h
    exact
      (by decide : (120 : ℚ) ≠ 0)
        ((isOfFinAddOrder_some_congruentNumberCurve_iff (n := 7) (by norm_num) _).mp h).1

private abbrev bits :=
  Fin 6 → ZMod 2

private abbrev A : bits :=
  ![1, 0, 0, 0, 0, 1]

private abbrev B : bits :=
  ![0, 0, 1, 0, 1, 1]

private abbrev C5 : bits :=
  ![1, 0, 0, 0, 0, 0]

private abbrev C7 : bits :=
  ![0, 0, 0, 0, 1, 0]

private def eight (t : bits) : Finset bits :=
  {0, A, B, A + B, t, t + A, t + B, t + A + B}

private lemma image {G : Type*} [AddCommGroup G] (d : G →+ bits) (x y p : G) (t : bits)
    (ht : t = C5 ∨ t = C7) (dx : d x = A) (dy : d y = B) (dp : d p = t)
    (bound : Nat.card d.range ≤ 8) :
    (∀ g : G, d g ∈ eight t) ∧ Nat.card d.range = 8 ∧ ∀ b ∈ eight t, ∃ g : G, d g = b := by
  classical
  have c : (eight t).card = 8 := by rcases ht with rfl | rfl <;> decide +kernel
  have sub : eight t ⊆ (d.range : Set bits).toFinset := by
    intro b hb; rw [Set.mem_toFinset]; change b ∈ d.range
    simp only [eight, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h | h | h | h | h | h | h | h <;> subst b
    · exact d.range.zero_mem
    · exact ⟨x, dx⟩
    · exact ⟨y, dy⟩
    · exact ⟨x + y, by rw [map_add, dx, dy]⟩
    · exact ⟨p, dp⟩
    · exact ⟨p + x, by rw [map_add, dp, dx]⟩
    · exact ⟨p + y, by rw [map_add, dp, dy]⟩
    · exact ⟨p + x + y, by rw [map_add, map_add, dp, dx, dy]⟩
  have card : (d.range : Set bits).toFinset.card = Nat.card d.range := by
    let e : ↥((d.range : Set bits).toFinset) ≃ d.range :=
      Equiv.subtypeEquivRight fun _ => Set.mem_toFinset
    exact
      (show (d.range : Set bits).toFinset.card = Nat.card ↥((d.range : Set bits).toFinset)
            by simp).trans
        (Nat.card_congr e)
  have eq := Finset.eq_of_subset_of_card_le sub (card.trans_le (bound.trans c.ge))
  exact
    ⟨fun g => eq ▸ Set.mem_toFinset.mpr ⟨g, rfl⟩, by rw [← card, ← eq, c], fun b hb =>
      Set.mem_toFinset.mp (sub hb)⟩

private abbrev V (G : Type*) [AddCommGroup G] :=
  ℚ ⊗[ℤ] G

private noncomputable abbrev rationalize {G : Type*} [AddCommGroup G] : G →+ V G :=
  (TensorProduct.mk ℤ ℚ G 1).toAddMonoidHom

private lemma jSpan {G : Type*} [AddCommGroup G] (S : Submodule ℚ (V G))
    (h : ∀ a : G, rationalize a ∈ S) : S = ⊤ := by
  apply top_unique; intro x _
  clear ‹x ∈ (⊤ : Submodule ℚ (V G))›
  induction x using TensorProduct.inductionOn with
  | tmul r a => simpa [rationalize, TensorProduct.smul_tmul'] using S.smul_mem r (h a)
  | add _ _ ha hb => exact S.add_mem ha hb

private lemma oneDim {G : Type*} [AddCommGroup G] [FiniteDimensional ℚ (V G)] (p : G)
    (np : rationalize p ≠ 0) (bound : finrank ℚ (V G) ≤ 1) :
    finrank ℚ (V G) = 1 ∧ ∀ a : G, ∃ q : ℚ, rationalize a = q • rationalize p := by
  let S := ℚ ∙ rationalize p; have d : finrank ℚ S = 1 := finrank_span_singleton np
  have ge : 1 ≤ finrank ℚ (V G) := d ▸ S.finrank_le
  have eq : S = ⊤ := Submodule.eq_top_of_finrank_eq (d.trans (ge.antisymm bound))
  refine ⟨bound.antisymm ge, fun a => ?_⟩; have h : rationalize a ∈ S := eq ▸ trivial
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h; exact ⟨q, hq.symm⟩

private lemma nzTensor {G : Type*} [AddCommGroup G] {p : G} (h : ¬IsOfFinAddOrder p) :
    rationalize p ≠ 0 := by
  let f := TensorProduct.mk ℤ ℚ G 1
  have base : IsBaseChange ℚ f :=
    IsBaseChange.of_equiv (LinearEquiv.refl ℚ _) (fun _ => rfl)
  let _descentLocalized : IsLocalizedModule (nonZeroDivisors ℤ) f :=
    (isLocalizedModule_iff_isBaseChange _ ℚ f).mpr base
  intro z; have eq : f p = f 0 := by rw [_root_.map_zero]; exact z
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ) f).mp eq
  apply h; apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
  exact
    ⟨c.val, mem_nonZeroDivisors_iff_ne_zero.mp c.prop, by
      change c.val • p = c.val • (0 : G) at hc; simpa using hc⟩

private lemma rationalSplit {G H L : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup L] [FiniteDimensional ℚ (V G)] [FiniteDimensional ℚ (V H)] (p : G)
    (q : H) (hp : ¬IsOfFinAddOrder p) (hq : ¬IsOfFinAddOrder q) (b1 : finrank ℚ (V G) ≤ 1)
    (b2 : finrank ℚ (V H) ≤ 1) (i : G →+ L) (j : H →+ L) (ii : Function.Injective i)
    (ji : Function.Injective j) (s : L →+ L) (inv : ∀ a, s (s a) = a)
    (plus : ∀ a, s a = a ↔ a ∈ i.range) (minus : ∀ a, s a = -a ↔ a ∈ j.range) :
    let v := rationalize (i p)
    let w := rationalize (j q)
    let τ := s.toIntLinearMap.baseChange ℚ
    finrank ℚ (V G) = 1 ∧
      finrank ℚ (V H) = 1 ∧
        finrank ℚ (V L) = 2 ∧
          LinearIndependent ℚ ![v, w] ∧
            (∀ a : V L, τ a = a ↔ ∃ r : ℚ, a = r • v) ∧
              (∀ a : V L, τ a = -a ↔ ∃ r : ℚ, a = r • w) := by
  classical
  intro v w τ; obtain ⟨og, gline⟩ := oneDim p (nzTensor hp) b1
  obtain ⟨oh, hline⟩ := oneDim q (nzTensor hq) b2
  have no {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (inj : Function.Injective f) (x : X) (hx : ¬IsOfFinAddOrder x) :
    ¬IsOfFinAddOrder (f x) := by
    rw [← addOrderOf_pos_iff, addOrderOf_injective f inj]
    exact fun a => hx (addOrderOf_pos_iff.mp a)
  have vn : v ≠ 0 := nzTensor (no i ii p hp); have wn : w ≠ 0 := nzTensor (no j ji q hq)
  have sv : τ v = v := by
    change (s.toIntLinearMap.baseChange ℚ) (1 ⊗ₜ[ℤ] i p) = _
    rw [LinearMap.baseChange_tmul]; change rationalize (s (i p)) = v
    rw [(plus _).mpr ⟨p, rfl⟩]
  have sw : τ w = -w := by
    change (s.toIntLinearMap.baseChange ℚ) (1 ⊗ₜ[ℤ] j q) = _
    rw [LinearMap.baseChange_tmul]; change rationalize (s (j q)) = -w
    rw [(minus _).mpr ⟨q, rfl⟩, map_neg]
  have li : LinearIndependent ℚ ![v, w] := by
    apply LinearIndependent.pair_iff.mpr; intro a b eq; have conj := congrArg τ eq
    simp only [map_add, map_smul, sv, sw, _root_.map_zero, smul_neg] at conj
    have a0 : (2 * a) • v = 0 := by
      rw [two_mul, add_smul]
      linear_combination (norm := module) eq + conj
    have b0 : (2 * b) • w = 0 := by
      rw [two_mul, add_smul]
      linear_combination (norm := module) eq - conj
    exact ⟨by simpa [vn] using a0, by simpa [wn] using b0⟩
  let S := span ℚ (Set.range ![v, w]); have vm : v ∈ S := subset_span ⟨0, rfl⟩
  have wm : w ∈ S := subset_span ⟨1, rfl⟩
  have top : S = ⊤ := by
    apply jSpan; intro a
    obtain ⟨g, hg⟩ := (plus (a + s a)).mp (by rw [map_add, inv, add_comm])
    obtain ⟨h, hh⟩ := (minus (a - s a)).mp (by rw [map_sub, inv, neg_sub])
    obtain ⟨c, hc⟩ := gline g; obtain ⟨d, hd⟩ := hline h
    have lift {X : Type} [AddCommGroup X] (f : X →+ L) {x y : X} {c : ℚ}
      (h : rationalize x = c • rationalize y) :
      rationalize (f x) = c • rationalize (f y) := by
      exact (congrArg (f.toIntLinearMap.baseChange ℚ) h).trans (map_smul ..)
    have expr : rationalize a = (1 / 2 : ℚ) • (c • v + d • w) := by
      rw [← lift i hc, ← lift j hd, hg, hh, map_add, map_sub]; module
    rw [expr]; exact S.smul_mem _ (S.add_mem (S.smul_mem _ vm) (S.smul_mem _ wm))
  let basis := Module.Basis.mk li top.ge
  have repr (a : V L) : ∃ c d : ℚ, a = c • v + d • w :=
    ⟨basis.repr a 0, basis.repr a 1, by
      simpa [basis, Fin.sum_univ_two] using (basis.sum_repr a).symm⟩
  refine ⟨og, oh, by simpa using finrank_eq_card_basis basis, li, ?_, ?_⟩
  · intro a; constructor
    · intro eq; obtain ⟨c, d, rfl⟩ := repr a
      simp only [map_add, map_smul, sv, sw, smul_neg] at eq
      have dz : (2 * d) • w = 0 := by
        rw [two_mul, add_smul]
        linear_combination (norm := module) -eq
      have d0 : d = 0 := by simpa [wn] using dz
      exact ⟨c, by simp [d0]⟩
    · rintro ⟨c, rfl⟩; rw [map_smul, sv]
  · intro a; constructor
    · intro eq; obtain ⟨c, d, rfl⟩ := repr a
      simp only [map_add, map_smul, sv, sw, smul_neg] at eq
      have cz : (2 * c) • v = 0 := by
        rw [two_mul, add_smul]
        linear_combination (norm := module) eq
      have c0 : c = 0 := by simpa [vn] using cz
      exact ⟨d, by simp [c0]⟩
    · rintro ⟨d, rfl⟩; rw [map_smul, sw, smul_neg]

private abbrev Gp (F : Type*) [Field F] [DecidableEq F] (n : ℕ) :=
  (cn F n).Point

private def coord {F : Type*} [Field F] [DecidableEq F] {n : ℕ} : Gp F n → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

private lemma ci {F : Type*} [Field F] [DecidableEq F] {n : ℕ} :
    Function.Injective (@coord F _ _ n) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, t, g⟩) eq <;> simp_all [coord]

private lemma negCoord {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (P : Gp F n) :
    coord (-P) = (coord P).map (fun q => (q.1, -q.2)) := by
  cases P with
  | zero => rfl
  | some x y h => simp [coord, neg_some, negY]

private lemma curveEq {F : Type*} [Field F] {n : ℕ} {x y : F}
    (h : (cn F n).Nonsingular x y) : y ^ 2 = x ^ 3 - (n : F) ^ 2 * x := by
  have eq := (Affine.equation_iff ..).mp h.1; dsimp [cn] at eq; linear_combination eq

private lemma rationalRanges {K : Type} [Field K] [CharZero K] [DecidableEq K] (u : K)
    (us : u ^ 2 = 35) (s : K ≃ₐ[ℚ] K) (su : s u = -u)
    (basis : ∀ x : K, ∃ a b : ℚ, x = a + b * u) (i : Gp ℚ 5 →+ Gp K 5)
    (j : Gp ℚ 7 →+ Gp K 5) (c : Gp K 5 →+ Gp K 5)
    (hi : ∀ P, coord (i P) = (coord P).map (fun q : ℚ × ℚ => ((q.1 : K), (q.2 : K))))
    (hj :
      ∀ P,
        coord (j P) =
          (coord P).map (fun q : ℚ × ℚ => ((5 / 7 : K) * q.1, (5 * u / 49 : K) * q.2)))
    (hc : ∀ P, coord (c P) = (coord P).map (fun q : K × K => (s q.1, s q.2))) :
    Function.Injective i ∧
      Function.Injective j ∧
        (∀ a, c (c a) = a) ∧
          (∀ a, c a = a ↔ a ∈ i.range) ∧ (∀ a, c a = -a ↔ a ∈ j.range) := by
  have un : u ≠ 0 := by intro z; rw [z] at us; norm_num at us
  have fixed (x : K) : s x = x ↔ ∃ a : ℚ, x = a := by
    constructor
    · obtain ⟨a, b, rfl⟩ := basis x
      simp only [map_add, map_mul, map_ratCast, su, mul_neg]; intro e
      have z : (b : K) * u = 0 := by linear_combination -e / 2
      rw [(mul_eq_zero.mp z).resolve_right un, zero_mul, add_zero]; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact map_ratCast _ _
  have anti (x : K) : s x = -x ↔ ∃ b : ℚ, x = (5 * u / 49 : K) * b := by
    have kn : (5 * u / 49 : K) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) un) (by norm_num)
    have ck : s (5 * u / 49) = -(5 * u / 49) := by simp [su, map_ofNat]; ring
    constructor
    · intro e
      obtain ⟨b, hb⟩ :=
        (fixed (x / (5 * u / 49))).mp (by rw [map_div₀, e, ck, neg_div_neg_eq])
      refine ⟨b, ?_⟩; field_simp at hb ⊢; linear_combination hb
    · rintro ⟨b, rfl⟩; rw [map_mul, ck, map_ratCast, neg_mul]
  have co (x : K) : s (s x) = x := by obtain ⟨a, b, rfl⟩ := basis x; simp [su]
  have ii : Function.Injective i := by
    intro a b e; apply ci; have h := congrArg coord e
    rw [hi, hi] at h; apply Option.map_injective _ h; rintro ⟨x, y⟩ ⟨x', y'⟩ eq
    exact
      Prod.ext (Rat.cast_injective (congrArg Prod.fst eq))
        (Rat.cast_injective (congrArg Prod.snd eq))
  have ji : Function.Injective j := by
    intro a b e; apply ci; have h := congrArg coord e
    rw [hj, hj] at h; apply Option.map_injective _ h; rintro ⟨x, y⟩ ⟨x', y'⟩ eq
    exact
      Prod.ext
        (Rat.cast_injective
          (mul_left_cancel₀ (by norm_num : (5 / 7 : K) ≠ 0) (congrArg Prod.fst eq)))
        (Rat.cast_injective
          (mul_left_cancel₀
            (div_ne_zero (mul_ne_zero (by norm_num) un) (by norm_num) :
              (5 * u / 49 : K) ≠ 0)
            (congrArg Prod.snd eq)))
  refine ⟨ii, ji, fun a => ci (by rw [hc, hc]; cases a <;> simp [coord, co]), ?_, ?_⟩
  · intro a; constructor
    · intro eq
      cases a with
      | zero => exact ⟨0, i.map_zero⟩
      | some x y h =>
        have g := congrArg coord eq; rw [hc] at g
        change Option.some (s x, s y) = Option.some (x, y) at g
        obtain ⟨X, rfl⟩ := (fixed x).mp (congrArg Prod.fst (Option.some.inj g))
        obtain ⟨Y, rfl⟩ := (fixed y).mp (congrArg Prod.snd (Option.some.inj g))
        have rat : Y ^ 2 = X ^ 3 - (5 : ℚ) ^ 2 * X := by exact_mod_cast curveEq h
        exact ⟨.some _ _ (ns (n := 5) (by decide) X Y rat), ci (by rw [hi]; rfl)⟩
    · rintro ⟨a, rfl⟩; apply ci; rw [hc, hi]; cases a <;> simp [coord]
  · intro a; constructor
    · intro eq
      cases a with
      | zero => exact ⟨0, j.map_zero⟩
      | some x y h =>
        have g := congrArg coord eq; rw [hc, negCoord] at g
        change Option.some (s x, s y) = Option.some (x, -y) at g
        obtain ⟨X, ex⟩ := (fixed x).mp (congrArg Prod.fst (Option.some.inj g))
        obtain ⟨Y, ey⟩ := (anti y).mp (congrArg Prod.snd (Option.some.inj g))
        let X' : ℚ := 7 * X / 5
        have hx : (5 / 7 : K) * (X' : K) = x := by rw [ex]; dsimp [X']; push_cast; ring
        have eqK : ((Y : K) ^ 2) = (X' : K) ^ 3 - (7 : K) ^ 2 * (X' : K) := by
          have curve := curveEq h; rw [← hx, ey] at curve
          linear_combination (norm := ring_nf)
            (343 / 125 : K) * curve - (1 / 35 : K) * (Y : K) ^ 2 * us
        have rat : Y ^ 2 = X' ^ 3 - (7 : ℚ) ^ 2 * X' := by exact_mod_cast eqK
        exact
          ⟨.some _ _ (ns (n := 7) (by decide) X' Y rat),
            ci
              (by rw [hj]; change Option.some (_, _) = Option.some (x, y); rw [hx, ← ey])⟩
    · rintro ⟨a, rfl⟩; apply ci; rw [hc, negCoord, hj]
      cases a <;> simp [coord, su, map_ofNat]; ring

private lemma affCount3at5 :
    Fintype.card { z : ZMod 3 × ZMod 3 // z.2 ^ 2 = z.1 ^ 3 - (5 : ZMod 3) ^ 2 * z.1 } +
        1 =
      4 :=
  by decide +kernel

private lemma affCount3at7 :
    Fintype.card { z : ZMod 3 × ZMod 3 // z.2 ^ 2 = z.1 ^ 3 - (7 : ZMod 3) ^ 2 * z.1 } +
        1 =
      4 :=
  by decide +kernel

private lemma affCount19at5 :
    Fintype.card
          { z : ZMod 19 × ZMod 19 // z.2 ^ 2 = z.1 ^ 3 - (5 : ZMod 19) ^ 2 * z.1 } +
        1 =
      20 :=
  by decide +kernel

private lemma affCount19at7 :
    Fintype.card
          { z : ZMod 19 × ZMod 19 // z.2 ^ 2 = z.1 ^ 3 - (7 : ZMod 19) ^ 2 * z.1 } +
        1 =
      20 :=
  by decide +kernel

private lemma reducedCount (l n : ℕ) [Fact l.Prime] (hl : l = 3 ∨ l = 19)
    (hn : n = 5 ∨ n = 7) : Nat.card (cn (ZMod l) n).Point = if l = 3 then 4 else 20 := by
  have el : (cn (ZMod l) n).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    rcases hl with rfl | rfl <;> rcases hn with rfl | rfl <;> decide +kernel +revert
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one]
  let eq :
    { z : ZMod l × ZMod l // (cn (ZMod l) n).Equation z.1 z.2 } ≃
      { z : ZMod l × ZMod l // z.2 ^ 2 = z.1 ^ 3 - (n : ZMod l) ^ 2 * z.1 } :=
    Equiv.subtypeEquivRight fun z => by
      rw [Affine.equation_iff]; dsimp [cn]
      constructor <;> intro h <;> linear_combination h
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card]
  rcases hl with rfl | rfl <;> rcases hn with rfl | rfl
  · exact affCount3at5
  · exact affCount3at7
  · exact affCount19at5
  · exact affCount19at7

private noncomputable abbrev enc (n : ℕ) (x y : ℚ) : bits :=
  ![if x < 0 then 1 else 0,
    ((x.num.natAbs.factorization 2 : ZMod 2) + (x.den.factorization 2 : ZMod 2)),
    ((x.num.natAbs.factorization n : ZMod 2) + (x.den.factorization n : ZMod 2)),
    if y < 0 then 1 else 0,
    ((y.num.natAbs.factorization 2 : ZMod 2) + (y.den.factorization 2 : ZMod 2)),
    ((y.num.natAbs.factorization n : ZMod 2) + (y.den.factorization n : ZMod 2))]

private lemma bitsData (n : ℕ) (hn : n = 5 ∨ n = 7) :
    enc n (-(n : ℚ) ^ 2) n = A ∧
      enc n n (2 * n) = B ∧ (n = 5 → enc n (-4) 1 = C5) ∧ (n = 7 → enc n 25 32 = C7) :=
  by rcases hn with rfl | rfl <;> decide +kernel

/--
**Two independent congruent-number points over the quadratic field of discriminant 140.**
Write $E_n$ for $y^2=x^3-n^2x$. The points $(-4,6)$ and $(25,120)$ on the curves for five
and seven have infinite order. Both curves have four rational torsion points, and their
reductions at three and nineteen have four and twenty points respectively. Use Milne's
prime two-descent bound for these two primes: the rank is at most one, or equivalently,
with finite generation and full rational two-torsion, there are at most eight classes
modulo doubles. Use the usual injective descent on that quotient: record the sign and
valuation parities at two and at $n$ of $x$ and $x+n$, replacing a zero factor by the
product of the two root differences. The four torsion images and their translates by the point of
infinite order give all eight classes for each curve. Both rational ranks are one.

Over $\mathbb Q(\sqrt{35})$ take the ordinary point homomorphisms for scalar extension,
the twist isomorphism and conjugation: on affine coordinates these send $(x,y)$ to
$(x,y)$, to $(5x/7,5\sqrt{35}\,y/49)$ and to the conjugates of its coordinates,
respectively. From these coordinate actions the invariant and anti-invariant points
descend to the curves for five and seven. Trace and antitrace then show that the rank
of the first curve over the quadratic field is two. Its rationalized eigenspaces are
spanned by $(-4,6)$ and $(125/7,600\sqrt{35}/49)$ respectively. This is not an integral
basis assertion.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf),
second edition, IV, Proposition 5.6, p. 132, and Exercise 5.9(2), p. 133. The explicit
two descent images and the quadratic-field rank calculation are deductions. -/
public theorem five_seven_descent_rank_over_root_thirty_five :
    let W (F : Type) [Field F] (n : ℕ) : WeierstrassCurve F := ⟨0, 0, 0, -(n : F) ^ 2, 0⟩
    let E (F : Type) [Field F] [DecidableEq F] (n : ℕ) := (W F n).toAffine.Point
    let addr {F : Type} [Field F] [DecidableEq F] {n : ℕ} : E F n → Option (F × F) :=
      fun P =>
      match P with
      | .zero => none
      | .some x y _ => some (x, y)
    ∃ (h5 : (W ℚ 5).toAffine.Nonsingular (-4) 6) (h7 :
      (W ℚ 7).toAffine.Nonsingular 25 120),
      let p : E ℚ 5 := .some _ _ h5
      let q : E ℚ 7 := .some _ _ h7
      ¬IsOfFinAddOrder p ∧
        ¬IsOfFinAddOrder q ∧
          (∀ n : ℕ,
              n = 5 ∨ n = 7 →
                Nat.card (AddCommGroup.torsion (E ℚ n)) = 4 ∧
                  ∀ l : ℕ,
                    ∀ [Fact l.Prime],
                      l = 3 ∨ l = 19 →
                        Nat.card (E (ZMod l) n) = if l = 3 then 4 else 20) ∧
            (∀ n : ℕ,
                n = 5 ∨ n = 7 →
                  let code (x y : ℚ) : Fin 6 → ZMod 2 :=
                    ![if x < 0 then 1 else 0,
                      ((x.num.natAbs.factorization 2 : ZMod 2) +
                        (x.den.factorization 2 : ZMod 2)),
                      ((x.num.natAbs.factorization n : ZMod 2) +
                        (x.den.factorization n : ZMod 2)),
                      if y < 0 then 1 else 0,
                      ((y.num.natAbs.factorization 2 : ZMod 2) +
                        (y.den.factorization 2 : ZMod 2)),
                      ((y.num.natAbs.factorization n : ZMod 2) +
                        (y.den.factorization n : ZMod 2))]
                  ∀ d : E ℚ n →+ (Fin 6 → ZMod 2),
                    Nat.card d.range ≤ 8 →
                      (∀ x y : ℚ,
                          ∀ h : (W ℚ n).toAffine.Nonsingular x y,
                            d (.some x y h) =
                              code (if x = 0 then -(n : ℚ) ^ 2 else x)
                                (if x = -(n : ℚ) then 2 * (n : ℚ) ^ 2 else x + n)) →
                        let a : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 1]
                        let b : Fin 6 → ZMod 2 := ![0, 0, 1, 0, 1, 1]
                        let t : Fin 6 → ZMod 2 :=
                          if n = 5 then ![1, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 1, 0]
                        (d.range : Set (Fin 6 → ZMod 2)) =
                            ↑({0, a, b, a + b, t, t + a, t + b, t + a + b} : Finset _) ∧
                          Nat.card d.range = 8) ∧
              ∀ [FiniteDimensional ℚ (ℚ ⊗[ℤ] E ℚ 5)] [FiniteDimensional ℚ (ℚ ⊗[ℤ] E ℚ 7)],
                Module.finrank ℚ (ℚ ⊗[ℤ] E ℚ 5) ≤ 1 →
                  Module.finrank ℚ (ℚ ⊗[ℤ] E ℚ 7) ≤ 1 →
                    ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (u : K)
                      (s : K ≃ₐ[ℚ] K),
                      u ^ 2 = 35 →
                        s u = -u →
                          (∀ x : K, ∃ a b : ℚ, x = a + b * u) →
                            ∀ (i : E ℚ 5 →+ E K 5) (j : E ℚ 7 →+ E K 5)
                              (c : E K 5 →+ E K 5),
                              (∀ P,
                                  addr (i P) =
                                    (addr P).map
                                      (fun a : ℚ × ℚ => ((a.1 : K), (a.2 : K)))) →
                                (∀ P,
                                    addr (j P) =
                                      (addr P).map
                                        (fun a : ℚ × ℚ =>
                                          ((5 / 7 : K) * a.1, (5 * u / 49 : K) * a.2))) →
                                  (∀ P,
                                      addr (c P) =
                                        (addr P).map (fun a : K × K => (s a.1, s a.2))) →
                                    let v := (1 : ℚ) ⊗ₜ[ℤ] i p
                                    let w := (1 : ℚ) ⊗ₜ[ℤ] j q
                                    let τ := c.toIntLinearMap.baseChange ℚ
                                    addr (j q) = Option.some (125 / 7, 600 * u / 49) ∧
                                      Module.finrank ℚ (ℚ ⊗[ℤ] E ℚ 5) = 1 ∧
                                        Module.finrank ℚ (ℚ ⊗[ℤ] E ℚ 7) = 1 ∧
                                          Module.finrank ℚ (ℚ ⊗[ℤ] E K 5) = 2 ∧
                                            LinearIndependent ℚ ![v, w] ∧
                                              (∀ a, τ a = a ↔ ∃ r : ℚ, a = r • v) ∧
                                                (∀ a, τ a = -a ↔ ∃ r : ℚ, a = r • w) := by
  intro W E addr
  refine ⟨ns (by decide) _ _ (by norm_num), ns (by decide) _ _ (by norm_num), ?_⟩
  intro p q
  refine ⟨infiniteP.1, infiniteP.2, ?_, ?_, ?_⟩
  · intro n hn; have nz : (n : ℚ) ≠ 0 := by rcases hn with rfl | rfl <;> norm_num
    exact
      ⟨(rationalTorsion_congruentNumberCurve_structure n nz).1, fun l _ hl =>
        reducedCount l n hl hn⟩
  · intro n hn code d le hd a b t; have positive : 0 < n := by omega
    let x : (cn ℚ n).Point := .some 0 0 (ns positive.ne' _ _ (by ring))
    let y : (cn ℚ n).Point := .some n 0 (ns positive.ne' _ _ (by ring))
    have pos : (n : ℚ) ≠ 0 := by positivity
    have hx : d x = A := by
      rw [show d x = _ from hd 0 0 _]
      simp only [ite_true, zero_add, ite_eq_right (neg_ne_zero.mpr pos).symm]
      exact (bitsData n hn).1
    have hy : d y = B := by
      rw [show d y = _ from hd n 0 _]
      have ne : (n : ℚ) ≠ -(n : ℚ) := fun e => pos (by linear_combination e / 2)
      rw [ite_eq_right pos, ite_eq_right ne, ← two_mul]; exact (bitsData n hn).2.1
    have exhibits : ∃ P : E ℚ n, d P = t ∧ (t = C5 ∨ t = C7) := by
      rcases hn with rfl | rfl
      · refine ⟨p, ?_, Or.inl rfl⟩; rw [show d p = _ from hd (-4) 6 _]
        convert (bitsData 5 (Or.inl rfl)).2.2.1 rfl using 1 <;> norm_num [code, enc, t]
      · refine ⟨q, ?_, Or.inr rfl⟩; rw [show d q = _ from hd 25 120 _]
        convert (bitsData 7 (Or.inr rfl)).2.2.2 rfl using 1 <;> norm_num [code, enc, t]
    obtain ⟨P, dp, ht⟩ := exhibits
    obtain ⟨sub, card, onto⟩ := image d x y P t ht hx hy dp le
    exact ⟨Set.ext (fun z => ⟨fun ⟨g, hg⟩ => hg ▸ sub g, onto z⟩), card⟩
  · intro _ _ b1 b2 K _ _ _ u s us su basis i j c hi hj hc v w τ
    have eqAddr {F : Type} [Field F] [DecidableEq F] {n : ℕ} (z : E F n) :
      addr z = coord z := by cases z <;> rfl
    simp only [eqAddr] at hi hj hc ⊢
    obtain ⟨ii, ji, inv, plus, minus⟩ := rationalRanges u us s su basis i j c hi hj hc
    refine
      ⟨?_, rationalSplit p q infiniteP.1 infiniteP.2 b1 b2 i j ii ji c inv plus minus⟩
    rw [hj]
    change
      Option.some ((5 / 7 : K) * (25 : ℚ), 5 * u / 49 * (120 : ℚ)) =
        Option.some (125 / 7, 600 * u / 49)
    congr 2 <;> push_cast <;> ring


end WeierstrassCurve
