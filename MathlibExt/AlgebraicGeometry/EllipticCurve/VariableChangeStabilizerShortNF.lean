/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizer
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Variable changes fixing a short Weierstrass curve

Let `F` be a field in which `2` and `3` are nonzero and let `W : y² = x³ + a x + b` be an elliptic
curve over `F` in short normal form (`WeierstrassCurve.IsShortNF`). This file shows:

* `WeierstrassCurve.mem_stabilizer_iff_of_isShortNF`: a variable change `C = (u, r, s, t)` fixes
  `W` exactly when `r = s = t = 0`, `u⁴ a = a` and `u⁶ b = b`;
* `WeierstrassCurve.stabilizerAddEquiv_some_of_isShortNF`: such a `C` acts on a nonsingular affine
  `F`-point by `(x, y) ↦ (u² x, u³ y)`;
* `WeierstrassCurve.stabilizerMulEquivRootsOfUnity`: `C ↦ u` is an isomorphism of the stabilizer
  of `W` onto the group `μₙ(F)` of `n`-th roots of unity in `F`, with the index `n = 6` if
  `j(W) = 0`, `n = 4` if `j(W) = 1728`, and `n = 2` otherwise
  (`WeierstrassCurve.stabilizerRootIndex`); `μₙ(F)` may have fewer than `n` elements, as for
  `y² = x³ + x` over `ℚ`, where `n = 4` but `μ₄(ℚ) = {±1}`;
* `WeierstrassCurve.natCard_stabilizer_of_isSepClosed`: over a separably closed field the
  stabilizer has exactly `n`, that is `6`, `4` or `2`, elements.

That every automorphism of the curve fixing the origin is induced by a variable change is not
proved here.

## References

* J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021; author's version
  <https://jmilne.org/math/Books/EC2.pdf>, Chapter IV, §7, the cases `ab ≠ 0`, `a = 0` and `b = 0`
  before Proposition 7.13, and Proposition 7.13, p. 140, which apply Chapter II, Theorem 2.1(b),
  p. 50.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, GTM 106, Springer, 2009,
  Theorem III.10.1 (cited as stated).
-/

@[expose] public section

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

open VariableChange

/-- **The variable changes fixing a short Weierstrass curve.** Let `F` be a field with `2 ≠ 0`
and `3 ≠ 0`, and let `W : y² = x³ + a x + b` be in short normal form. A variable change
`C = (u, r, s, t)` satisfies `C • W = W` exactly when `r = s = t = 0`, `u⁴ a = a` and `u⁶ b = b`. -/
theorem mem_stabilizer_iff_of_isShortNF [W.IsShortNF] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (C : VariableChange F) :
    C ∈ MulAction.stabilizer (VariableChange F) W ↔
      C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ (C.u : F) ^ 4 * W.a₄ = W.a₄ ∧ (C.u : F) ^ 6 * W.a₆ = W.a₆ := by
  rw [MulAction.mem_stabilizer_iff]
  have h1 := W.a₁_of_isShortNF
  have h2' := W.a₂_of_isShortNF
  have h3' := W.a₃_of_isShortNF
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hui : ((C.u⁻¹ : Fˣ) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  constructor
  · intro h
    have e1 := congrArg WeierstrassCurve.a₁ h
    have e2 := congrArg WeierstrassCurve.a₂ h
    have e3 := congrArg WeierstrassCurve.a₃ h
    have e4 := congrArg WeierstrassCurve.a₄ h
    have e6 := congrArg WeierstrassCurve.a₆ h
    rw [variableChange_a₁, hui, h1] at e1
    rw [variableChange_a₂, hui, h1, h2'] at e2
    rw [variableChange_a₃, hui, h1, h3'] at e3
    rw [variableChange_a₄, hui, h1, h2', h3'] at e4
    rw [variableChange_a₆, hui, h1, h2', h3'] at e6
    have hs : C.s = 0 := by
      have : (C.u : F)⁻¹ * (2 * C.s) = 0 := by simpa using e1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (inv_ne_zero hu)
      · exact (mul_eq_zero.mp h).resolve_left h2
    have hr : C.r = 0 := by
      have : (C.u : F)⁻¹ ^ 2 * (3 * C.r - C.s ^ 2) = 0 := by simpa using e2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) (inv_ne_zero hu)
      · rw [hs] at h
        exact (mul_eq_zero.mp (by simpa using h)).resolve_left h3
    have ht : C.t = 0 := by
      have : (C.u : F)⁻¹ ^ 3 * (C.r * 0 + 2 * C.t) = 0 := by simpa using e3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff three_ne_zero |>.mp h) (inv_ne_zero hu)
      · exact (mul_eq_zero.mp (by simpa using h)).resolve_left h2
    refine ⟨hr, hs, ht, ?_, ?_⟩
    · rw [hr, hs, ht] at e4
      have : (C.u : F)⁻¹ ^ 4 * W.a₄ = W.a₄ := by simpa using e4
      field_simp at this
      linear_combination -this
    · rw [hr, ht] at e6
      have : (C.u : F)⁻¹ ^ 6 * W.a₆ = W.a₆ := by simpa using e6
      field_simp at this
      linear_combination -this
  · rintro ⟨hr, hs, ht, h4, h6⟩
    ext
    · rw [variableChange_a₁, hui, h1, hs]; simp
    · rw [variableChange_a₂, hui, h1, h2', hr, hs]; simp
    · rw [variableChange_a₃, hui, h1, h3', hr, ht]; simp
    · rw [variableChange_a₄, hui, h1, h2', h3', hr, hs, ht]
      field_simp
      linear_combination -h4
    · rw [variableChange_a₆, hui, h1, h2', h3', hr, ht]
      field_simp
      linear_combination -h6

/-- On a short Weierstrass curve (over a field with `2 ≠ 0` and `3 ≠ 0`), a variable change
`C = (u, r, s, t)` fixing `W` acts on a nonsingular affine `F`-point `(x, y)` by
`(x, y) ↦ (u² x, u³ y)`. -/
theorem stabilizerAddEquiv_some_of_isShortNF [DecidableEq F] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (C : MulAction.stabilizer (VariableChange F) W) {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    ∃ h' : W.toAffine.Nonsingular ((C.1.u : F) ^ 2 * x) ((C.1.u : F) ^ 3 * y),
      stabilizerAddEquiv W C (.some x y h) = .some _ _ h' := by
  obtain ⟨hr, hs, ht, -, -⟩ := (mem_stabilizer_iff_of_isShortNF W h2 h3 C.1).mp C.2
  have key : ∀ {a b a' b' : F} (ha : a = a') (hb : b = b') (hab : W.toAffine.Nonsingular a b),
      ∃ h'' : W.toAffine.Nonsingular a' b', Affine.Point.some a b hab = .some a' b' h'' := by
    intro a b a' b' ha hb hab
    subst ha hb
    exact ⟨hab, rfl⟩
  rw [stabilizerAddEquiv_some]
  exact key (by rw [hr, add_zero]) (by rw [hs, ht]; ring) _

open scoped Classical in
/-- The root-of-unity index `n` of an elliptic curve in short normal form: `6` if `j = 0`, `4` if
`j = 1728`, and `2` otherwise. The variable changes fixing the curve form a group isomorphic to the
`n`-th roots of unity `μₙ(F)` (`WeierstrassCurve.stabilizerMulEquivRootsOfUnity`), which has `n`
elements over a separably closed field (`WeierstrassCurve.natCard_stabilizer_of_isSepClosed`) and
may have fewer otherwise. -/
noncomputable def stabilizerRootIndex [W.IsElliptic] : ℕ :=
  if W.j = 0 then 6 else if W.j = 1728 then 4 else 2

private theorem j_eq_zero_iff_of_isShortNF [W.IsElliptic] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : W.j = 0 ↔ W.a₄ = 0 := by
  have hΔ : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
    have := W.isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at this
    exact right_ne_zero_of_mul this
  have h6912 : (6912 : F) ≠ 0 := by
    have : (6912 : F) = 2 ^ 8 * 3 ^ 3 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  rw [j_of_isShortNF, div_eq_zero_iff, or_iff_left hΔ, mul_eq_zero, or_iff_right h6912,
    pow_eq_zero_iff three_ne_zero]

private theorem j_eq_1728_iff_of_isShortNF [W.IsElliptic] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : W.j = 1728 ↔ W.a₆ = 0 := by
  have hΔ : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
    have := W.isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at this
    exact right_ne_zero_of_mul this
  have hc : (46656 : F) ≠ 0 := by
    have : (46656 : F) = 2 ^ 6 * 3 ^ 6 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  rw [j_of_isShortNF, div_eq_iff hΔ]
  constructor
  · intro h
    have : 46656 * W.a₆ ^ 2 = 0 := by linear_combination -h
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hc)
  · intro h
    rw [h]
    ring

/-- For an elliptic curve `W : y² = x³ + a x + b` in short normal form over a field with `2 ≠ 0`
and `3 ≠ 0`, the units `c` with `c⁴ a = a` and `c⁶ b = b` are the `n`-th roots of unity, for
`n = stabilizerRootIndex W`. -/
theorem pow_four_and_pow_six_iff_mem_rootsOfUnity [W.IsElliptic] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (c : Fˣ) :
    ((c : F) ^ 4 * W.a₄ = W.a₄ ∧ (c : F) ^ 6 * W.a₆ = W.a₆) ↔
      c ∈ rootsOfUnity (stabilizerRootIndex W) F := by
  have hΔ : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
    have := W.isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at this
    exact right_ne_zero_of_mul this
  have key : ∀ (n : ℕ) (x : F), x ≠ 0 → ((c : F) ^ n * x = x ↔ (c : F) ^ n = 1) := fun n x hx => by
    constructor
    · intro h; exact mul_right_cancel₀ hx (by rw [h, one_mul])
    · intro h; rw [h, one_mul]
  have hunit : ∀ n : ℕ, (c ∈ rootsOfUnity n F ↔ (c : F) ^ n = 1) := fun n => by
    rw [mem_rootsOfUnity, ← Units.val_eq_one, Units.val_pow_eq_pow_val]
  rw [stabilizerRootIndex, j_eq_zero_iff_of_isShortNF W h2 h3, j_eq_1728_iff_of_isShortNF W h2 h3]
  by_cases ha : W.a₄ = 0
  · have hb : W.a₆ ≠ 0 := fun hb => hΔ (by rw [ha, hb]; ring)
    simp only [ha, ↓reduceIte]
    rw [hunit, key 6 _ hb]
    simp
  · simp only [ha, ↓reduceIte]
    by_cases hb : W.a₆ = 0
    · simp only [hb, ↓reduceIte]
      rw [hunit, key 4 _ ha]
      simp
    · simp only [hb, ↓reduceIte]
      rw [hunit, key 4 _ ha, key 6 _ hb]
      constructor
      · rintro ⟨h4, h6⟩
        have : (c : F) ^ 2 * (c : F) ^ 4 = 1 := by rw [← pow_add]; exact h6
        rwa [h4, mul_one] at this
      · intro h
        exact ⟨by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, one_pow],
          by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h, one_pow]⟩

/-- The hom `C ↦ u` from the variable changes fixing an elliptic curve `W` in short normal form
(over a field with `2 ≠ 0` and `3 ≠ 0`) to the `n`-th roots of unity, for the index
`n = stabilizerRootIndex W`. -/
noncomputable def stabilizerToRootsOfUnity [W.IsElliptic] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) :
    MulAction.stabilizer (VariableChange F) W →* rootsOfUnity (stabilizerRootIndex W) F where
  toFun C := ⟨C.1.u, (pow_four_and_pow_six_iff_mem_rootsOfUnity W h2 h3 C.1.u).mp
    (let h := (mem_stabilizer_iff_of_isShortNF W h2 h3 C.1).mp C.2; ⟨h.2.2.2.1, h.2.2.2.2⟩)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **Variable changes fixing a short Weierstrass curve.** Let `F` be a field with `2 ≠ 0` and
`3 ≠ 0`, and let `W : y² = x³ + a x + b` be an elliptic curve over `F` in short normal form. Then
`C ↦ u` is an isomorphism of the group of variable changes `C = (u, r, s, t)` fixing `W` onto the
group `μₙ(F)` of `n`-th roots of unity in `F`, where `n = 6` if `j(W) = 0`, `n = 4` if
`j(W) = 1728`, and `n = 2`, so `μ₂ = {±1}`, otherwise (`WeierstrassCurve.stabilizerRootIndex`). -/
noncomputable def stabilizerMulEquivRootsOfUnity [W.IsElliptic] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) :
    MulAction.stabilizer (VariableChange F) W ≃* rootsOfUnity (stabilizerRootIndex W) F :=
  MulEquiv.ofBijective (stabilizerToRootsOfUnity W h2 h3) <| by
    constructor
    · intro C C' h
      have hu : C.1.u = C'.1.u := congrArg Subtype.val h
      obtain ⟨hr, hs, ht, -, -⟩ := (mem_stabilizer_iff_of_isShortNF W h2 h3 C.1).mp C.2
      obtain ⟨hr', hs', ht', -, -⟩ := (mem_stabilizer_iff_of_isShortNF W h2 h3 C'.1).mp C'.2
      apply Subtype.ext
      rcases C with ⟨⟨u, r, s, t⟩, _⟩
      rcases C' with ⟨⟨u', r', s', t'⟩, _⟩
      simp only at hu hr hs ht hr' hs' ht'
      subst hu hr hs ht hr' hs' ht'
      rfl
    · intro c
      have hc := (pow_four_and_pow_six_iff_mem_rootsOfUnity W h2 h3 c.1).mpr c.2
      refine ⟨⟨⟨c.1, 0, 0, 0⟩, (mem_stabilizer_iff_of_isShortNF W h2 h3 _).mpr
        ⟨rfl, rfl, rfl, hc.1, hc.2⟩⟩, rfl⟩

@[simp]
theorem stabilizerMulEquivRootsOfUnity_apply [W.IsElliptic] [W.IsShortNF] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (C : MulAction.stabilizer (VariableChange F) W) :
    ((stabilizerMulEquivRootsOfUnity W h2 h3 C : Fˣ)) = C.1.u :=
  rfl

/-- Over a separably closed field with `2 ≠ 0` and `3 ≠ 0`, the variable changes fixing an
elliptic curve in short normal form number `6` if `j = 0`, `4` if `j = 1728`, and `2`
otherwise. -/
theorem natCard_stabilizer_of_isSepClosed [IsSepClosed F] [W.IsElliptic] [W.IsShortNF]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (MulAction.stabilizer (VariableChange F) W) = stabilizerRootIndex W := by
  rw [Nat.card_congr (stabilizerMulEquivRootsOfUnity W h2 h3).toEquiv]
  have hn : stabilizerRootIndex W = 6 ∨ stabilizerRootIndex W = 4 ∨ stabilizerRootIndex W = 2 := by
    unfold stabilizerRootIndex
    split_ifs <;> simp
  have hne : ((stabilizerRootIndex W : ℕ) : F) ≠ 0 := by
    rcases hn with h | h | h <;> rw [h]
    · have : ((6 : ℕ) : F) = 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero h2 h3
    · have : ((4 : ℕ) : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    · exact_mod_cast h2
  have : NeZero ((stabilizerRootIndex W : ℕ) : F) := ⟨hne⟩
  have : NeZero (stabilizerRootIndex W) := ⟨fun h => hne (by rw [h, Nat.cast_zero])⟩
  have := IsSepClosed.hasEnoughRootsOfUnity F (stabilizerRootIndex W)
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity F (stabilizerRootIndex W)

end WeierstrassCurve
