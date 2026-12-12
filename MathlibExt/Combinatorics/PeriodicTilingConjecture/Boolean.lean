/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Expressible
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.BooleanLib.Compat
public import Mathlib.Data.ZMod.Basic

/-!
# Expressing boolean functions

Section 6 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024), on the group `ℤ × ℤ × (ℤ/2ℤ)³` with the three involutions `e`, `e'`,
`e''` generating the factor `(ℤ/2ℤ)³`. A tuple of functions into `ℤ/2^Mℤ` is *compatible boolean*
if it has the form `α x i = a i + b * β x i` with `b` odd and `β x i ∈ {0, 1}` flipping along `e`
and invariant along `e'` and `e''` (Definition 6.4 with the normalization (6.7)). We show that
symmetric pointwise boolean constraints (Proposition 6.7) and boolean periodized permutations
(Proposition 6.9) are weakly expressible.

## Implementation notes

* Proposition 6.5 is proved for an arbitrary finite index type. The auxiliary functions
  `β_i, γ_i, τ', τ''` of the paper are the coordinates of the finite group `CompatAuxK`. In the
  lifting direction, `β_i` and `γ_i` are the majority and the parity of the three bits of
  `α_i, τ', τ''`; the converse direction uses the arithmetic core of Lemma 6.3
  (`BooleanLib.odd_step_eq_or_eq_neg`).
* Proposition 6.7 is proved without padding `W` to an odd size: for every excluded pattern `ε`
  there are `|W| - 2` auxiliary bits, and the bit pattern at `x` and `x + e` is chosen using the
  `e`-coordinate of `x` (`BooleanLib.omegaBit`). All auxiliary bits are part of one compatible
  boolean tuple together with `α`, so no uniqueness of the normalization is needed there.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

/-- The group `ℤ² × (ℤ/2ℤ)³` on which the Sudoku puzzle is encoded. -/
abbrev BGroup : Type := ℤ × ℤ × (ZMod 2 × ZMod 2 × ZMod 2)

/-- The involution `e` of `BGroup` (first `ℤ/2ℤ` factor). -/
def be : BGroup := (0, 0, (1, 0, 0))

/-- The involution `e'` of `BGroup` (second `ℤ/2ℤ` factor). -/
def be' : BGroup := (0, 0, (0, 1, 0))

/-- The involution `e''` of `BGroup` (third `ℤ/2ℤ` factor). -/
def be'' : BGroup := (0, 0, (0, 0, 1))

variable {W : Type} {M : ℕ}

/-- `(a, b, β)` represents the tuple `α` as a compatible boolean tuple: `b` is odd,
`α x i = a i + b * β x i` with `β` valued in `{0, 1}`, `β` flips along `e`, and `β` is invariant
along `e'` and `e''`. -/
def CompatibleBooleanRep (α : BGroup → W → ZMod (2 ^ M)) (a : W → ZMod (2 ^ M))
    (b : ZMod (2 ^ M)) (β : BGroup → W → Bool) : Prop :=
  Odd b.val ∧ (∀ x i, α x i = a i + b * (if β x i then 1 else 0)) ∧
    (∀ x i, β (x + be) i = !β x i) ∧ (∀ x, β (x + be') = β x) ∧ (∀ x, β (x + be'') = β x)

/-- **Compatible boolean property** (Definition 6.4, in the normalized form (6.7)): `α` has a
compatible boolean representation `α x i = a i + b * [β x i]` with one odd `b` for all `i`, where
`β` flips along `e` and is invariant along `e'` and `e''`. -/
def CompatibleBoolean (α : BGroup → W → ZMod (2 ^ M)) : Prop :=
  ∃ a b β, CompatibleBooleanRep α a b β

/-- **Property `P_Ω`** (Definition 6.6): a compatible boolean tuple whose normalized boolean
values lie in `Ω` at every point. -/
def PropOmega (Ω : Set (W → Bool)) (α : BGroup → W → ZMod (2 ^ M)) : Prop :=
  ∃ a b β, CompatibleBooleanRep α a b β ∧ ∀ x, β x ∈ Ω

/-- **Boolean periodized permutation along `v`** (Definition 6.8): a compatible boolean tuple of
`W` functions whose normalized values along `x, x + v, …, x + (2^W - 1) v` run through `{0,1}^W`
bijectively, for every `x`. -/
def BoolPerm {W : ℕ} (v : BGroup) (α : BGroup → Fin W → ZMod (2 ^ M)) : Prop :=
  ∃ a b β, CompatibleBooleanRep α a b β ∧
    ∀ x, Function.Bijective (fun j : Fin (2 ^ W) => β (x + (j : ℕ) • v))

/-! ### Compatible boolean functions (Proposition 6.5) -/

namespace BooleanLib

/-- The auxiliary values `(β, γ, τ', τ'')` of the proof of Proposition 6.5. -/
abbrev CompatAuxK (W : Type) (M : ℕ) : Type :=
  (W → ZMod (2 ^ M)) × (W → ZMod (2 ^ M)) × ZMod (2 ^ M) × ZMod (2 ^ M)

/-- The property `P*` of the proof of Proposition 6.5, on `F = (α, β, γ, τ', τ'')`:
`αᵢ`, `βᵢ`, `γᵢ`, `τ'`, `τ''` are `e`-boolean, `α` is `⟨e', e''⟩`-periodic, `τ'` is
`⟨e + e', e''⟩`-periodic, `τ''` is `⟨e', e + e''⟩`-periodic, and
`αᵢ + τ' + τ'' - 2 βᵢ - γᵢ` is constant for every `i`. -/
def CompatAux (F : BGroup → (W → ZMod (2 ^ M)) × CompatAuxK W M) : Prop :=
  (∀ i, IsBool be (fun x => (F x).1 i)) ∧
  (∀ x, (F (x + be')).1 = (F x).1) ∧ (∀ x, (F (x + be'')).1 = (F x).1) ∧
  (∀ i, IsBool be (fun x => (F x).2.1 i)) ∧
  (∀ i, IsBool be (fun x => (F x).2.2.1 i)) ∧
  IsBool be (fun x => (F x).2.2.2.1) ∧
  (∀ x, (F (x + (be + be'))).2.2.2.1 = (F x).2.2.2.1) ∧
  (∀ x, (F (x + be'')).2.2.2.1 = (F x).2.2.2.1) ∧
  IsBool be (fun x => (F x).2.2.2.2) ∧
  (∀ x, (F (x + be')).2.2.2.2 = (F x).2.2.2.2) ∧
  (∀ x, (F (x + (be + be''))).2.2.2.2 = (F x).2.2.2.2) ∧
  (∀ i, ∃ z, ∀ x, (F x).1 i + (F x).2.2.2.1 + (F x).2.2.2.2 - (F x).2.1 i - (F x).2.1 i -
    (F x).2.2.1 i = z)

/-- The property `P*` of the proof of Proposition 6.5 is weakly expressible: it is a
conjunction of instances of Proposition 6.2, periodicity (Corollary 5.4) and linear constraints
(Corollary 5.5), transported by Lemma 4.22. -/
theorem weaklyExpressible_compatAux [Finite W] (hM : 2 ≤ M) :
    WeaklyExpressible (CompatAux (W := W) (M := M)) := by
  have hM1 : 1 ≤ M := by omega
  have hB := (expressible_isBool (G := BGroup) hM1 be).weaklyExpressible
  let pA : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ (W → ZMod (2 ^ M)) := AddMonoidHom.fst _ _
  let pB : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ (W → ZMod (2 ^ M)) :=
    (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  let pC : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ (W → ZMod (2 ^ M)) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _)
  let pT : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ ZMod (2 ^ M) :=
    (((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _)).comp
      (AddMonoidHom.snd _ _)
  let pU : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ ZMod (2 ^ M) :=
    (((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _)).comp
      (AddMonoidHom.snd _ _)
  let ev (i : W) : (W → ZMod (2 ^ M)) →+ ZMod (2 ^ M) := Pi.evalAddMonoidHom _ i
  have sA : Function.Surjective pA := fun y => ⟨(y, 0), rfl⟩
  have sT : Function.Surjective pT := fun y => ⟨(0, 0, 0, y, 0), rfl⟩
  have sU : Function.Surjective pU := fun y => ⟨(0, 0, 0, 0, y), rfl⟩
  have sev : ∀ (p : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ (W → ZMod (2 ^ M))),
      Function.Surjective p → ∀ i, Function.Surjective ((ev i).comp p) := by
    intro p hp i y
    obtain ⟨z, hz⟩ := hp (fun _ => y)
    exact ⟨z, by simp [ev, hz]⟩
  have sB : Function.Surjective pB := fun y => ⟨(0, y, 0, 0, 0), rfl⟩
  have sC : Function.Surjective pC := fun y => ⟨(0, 0, y, 0, 0), rfl⟩
  have per {H₁ : Type} [AddCommGroup H₁] (p : (W → ZMod (2 ^ M)) × CompatAuxK W M →+ H₁)
      (hp : Function.Surjective p) (v : BGroup) :
      WeaklyExpressible (fun F : BGroup → (W → ZMod (2 ^ M)) × CompatAuxK W M =>
        ∀ x, p (F (x + v)) = p (F x)) :=
    (expressible_periodic (H := H₁) v).weaklyExpressible.comp_surjective p hp
  have h1 := weaklyExpressible_forall fun i => hB.comp_surjective _ (sev pA sA i)
  have h4 := weaklyExpressible_forall fun i => hB.comp_surjective _ (sev pB sB i)
  have h5 := weaklyExpressible_forall fun i => hB.comp_surjective _ (sev pC sC i)
  have h6 := hB.comp_surjective _ sT
  have h9 := hB.comp_surjective _ sU
  have h12 := weaklyExpressible_forall fun i =>
    (expressible_const_comp (G := BGroup) ((ev i).comp pA + pT + pU - (ev i).comp pB -
      (ev i).comp pB - (ev i).comp pC)).weaklyExpressible
  exact (h1.and ((per pA sA be').and ((per pA sA be'').and (h4.and (h5.and (h6.and
    ((per pT sT (be + be')).and ((per pT sT be'').and (h9.and ((per pU sU be').and
    ((per pU sU (be + be'')).and h12))))))))))).congr fun F => Iff.rfl

/-- The bit `τ'` of the proof of Proposition 6.5: flips along `e` and `e'`, invariant along
`e''`. -/
def tauBit₁ (x : BGroup) : Bool := decide (x.2.2.1 = x.2.2.2.1)

/-- The bit `τ''` of the proof of Proposition 6.5: flips along `e` and `e''`, invariant along
`e'`. -/
def tauBit₂ (x : BGroup) : Bool := decide (x.2.2.1 = x.2.2.2.2)

/-- The majority of three bits. -/
def maj3 (p q r : Bool) : Bool := (p && q) || (p && r) || (q && r)

/-- The parity of three bits. -/
def xor3 (p q r : Bool) : Bool := xor p (xor q r)

/-- Majority commutes with negating all three bits. -/
theorem maj3_not (p q r : Bool) : maj3 (!p) (!q) (!r) = !maj3 p q r := by
  cases p <;> cases q <;> cases r <;> rfl

/-- Parity commutes with negating all three bits. -/
theorem xor3_not (p q r : Bool) : xor3 (!p) (!q) (!r) = !xor3 p q r := by
  cases p <;> cases q <;> cases r <;> rfl

/-- Binary expansion of a sum of three bits. -/
theorem ind_add_ind_add_ind {R : Type*} [CommRing R] (p q r : Bool) :
    ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) : R) =
      (if maj3 p q r then 1 else 0) + (if maj3 p q r then 1 else 0) +
        (if xor3 p q r then 1 else 0) := by
  cases p <;> cases q <;> cases r <;> simp [maj3, xor3]

/-- Shifting one side of an equation in `ℤ/2ℤ` by `1` negates it. -/
theorem zmod_two_decide_add_one (u v : ZMod 2) : decide (u + 1 = v) = !decide (u = v) := by
  revert u v; decide

/-- Shifting both sides of an equation in `ℤ/2ℤ` by `1` does not change it. -/
theorem zmod_two_decide_add_one_add_one (u v : ZMod 2) :
    decide (u + 1 = v + 1) = decide (u = v) := by
  revert u v; decide

/-- `τ'` flips along `e`. -/
theorem tauBit₁_add_be (x : BGroup) : tauBit₁ (x + be) = !tauBit₁ x := by
  simp only [tauBit₁, be, Prod.snd_add, Prod.fst_add, add_zero]
  exact zmod_two_decide_add_one _ _

/-- `τ'` is invariant along `e + e'`. -/
theorem tauBit₁_add_be_be' (x : BGroup) : tauBit₁ (x + (be + be')) = tauBit₁ x :=
  zmod_two_decide_add_one_add_one _ _

/-- `τ'` is invariant along `e''`. -/
theorem tauBit₁_add_be'' (x : BGroup) : tauBit₁ (x + be'') = tauBit₁ x := by
  simp [tauBit₁, be'']

/-- `τ''` flips along `e`. -/
theorem tauBit₂_add_be (x : BGroup) : tauBit₂ (x + be) = !tauBit₂ x := by
  simp only [tauBit₂, be, Prod.snd_add, Prod.fst_add, add_zero]
  exact zmod_two_decide_add_one _ _

/-- `τ''` is invariant along `e'`. -/
theorem tauBit₂_add_be' (x : BGroup) : tauBit₂ (x + be') = tauBit₂ x := by
  simp [tauBit₂, be']

/-- `τ''` is invariant along `e + e''`. -/
theorem tauBit₂_add_be_be'' (x : BGroup) : tauBit₂ (x + (be + be'')) = tauBit₂ x :=
  zmod_two_decide_add_one_add_one _ _

/-- A compatible boolean tuple lifts to a solution of `P*` (first half of the proof of
Proposition 6.5). -/
theorem exists_compatAux_of_rep {α : BGroup → W → ZMod (2 ^ M)} {a : W → ZMod (2 ^ M)}
    {b : ZMod (2 ^ M)} {β : BGroup → W → Bool} (h : CompatibleBooleanRep α a b β) :
    ∃ B : BGroup → CompatAuxK W M, CompatAux (fun x => (α x, B x)) := by
  obtain ⟨hb, hα, hflip, h', h''⟩ := h
  let ι : Bool → ZMod (2 ^ M) := fun t => if t then 1 else 0
  refine ⟨fun x => (fun i => b * ι (maj3 (β x i) (tauBit₁ x) (tauBit₂ x)),
    fun i => b * ι (xor3 (β x i) (tauBit₁ x) (tauBit₂ x)), b * ι (tauBit₁ x),
    b * ι (tauBit₂ x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => ⟨a i, b, hb, fun x => β x i, fun x => hα x i, fun x => hflip x i⟩
  · intro x; funext i; simp only [hα, h']
  · intro x; funext i; simp only [hα, h'']
  · refine fun i => ⟨0, b, hb, fun x => maj3 (β x i) (tauBit₁ x) (tauBit₂ x),
      fun x => by simp [ι], fun x => ?_⟩
    simp only [hflip, tauBit₁_add_be, tauBit₂_add_be, maj3_not]
  · refine fun i => ⟨0, b, hb, fun x => xor3 (β x i) (tauBit₁ x) (tauBit₂ x),
      fun x => by simp [ι], fun x => ?_⟩
    simp only [hflip, tauBit₁_add_be, tauBit₂_add_be, xor3_not]
  · exact ⟨0, b, hb, tauBit₁, fun x => by simp [ι], tauBit₁_add_be⟩
  · intro x; simp only [tauBit₁_add_be_be']
  · intro x; simp only [tauBit₁_add_be'']
  · exact ⟨0, b, hb, tauBit₂, fun x => by simp [ι], tauBit₂_add_be⟩
  · intro x; simp only [tauBit₂_add_be']
  · intro x; simp only [tauBit₂_add_be_be'']
  · refine fun i => ⟨a i, fun x => ?_⟩
    simp only [hα]
    linear_combination b * ind_add_ind_add_ind (R := ZMod (2 ^ M)) (β x i) (tauBit₁ x)
      (tauBit₂ x)

/-- A boolean representation turns periodicity of the function into periodicity of its
bit. -/
theorem bit_add_eq_of_eq {G : Type*} [AddCommGroup G] (hM : 1 ≤ M) {f : G → ZMod (2 ^ M)}
    {a b : ZMod (2 ^ M)} {p : G → Bool} (hb : Odd b.val)
    (hp : ∀ x, f x = a + b * (if p x then 1 else 0)) {x v : G} (h : f (x + v) = f x) :
    p (x + v) = p x :=
  ind_inj_of_odd hM hb (add_left_cancel (by rw [← hp, ← hp, h]))

/-- `e` has order two. -/
theorem be_add_be : be + be = 0 := rfl

/-- `e'` has order two. -/
theorem be'_add_be' : be' + be' = 0 := rfl

/-- `e''` has order two. -/
theorem be''_add_be'' : be'' + be'' = 0 := rfl

/-- The values `2 d [u] + g [w]` lie in `{0, g, 2d, 2d + g}`. -/
theorem two_mul_d_add_mem {d g : ZMod (2 ^ M)} (u w : Bool) :
    2 * (d * (if u then 1 else 0)) + g * (if w then 1 else 0) = 0 ∨
      2 * (d * (if u then 1 else 0)) + g * (if w then 1 else 0) = g ∨
      2 * (d * (if u then 1 else 0)) + g * (if w then 1 else 0) = 2 * d ∨
      2 * (d * (if u then 1 else 0)) + g * (if w then 1 else 0) = 2 * d + g := by
  cases u <;> cases w <;> simp

/-- **Compatibility of one coordinate with `τ'`** (the second half of the proof of
Proposition 6.5, via Lemma 6.3): in a solution of `P*`, the odd step `b` of `αᵢ` and the odd
step `k` of `τ'` satisfy `b = ± k`. -/
theorem step_eq_or_eq_neg (hM : 2 ≤ M) {fα fβ fγ fτ fυ : BGroup → ZMod (2 ^ M)}
    {a b h k : ZMod (2 ^ M)} {p q : BGroup → Bool} (hb : Odd b.val) (hk : Odd k.val)
    (hp : ∀ x, fα x = a + b * (if p x then 1 else 0)) (hpf : ∀ x, p (x + be) = !p x)
    (hα' : ∀ x, fα (x + be') = fα x) (hα'' : ∀ x, fα (x + be'') = fα x)
    (hq : ∀ x, fτ x = h + k * (if q x then 1 else 0)) (hqf : ∀ x, q (x + be) = !q x)
    (hτ' : ∀ x, fτ (x + (be + be')) = fτ x) (hτ'' : ∀ x, fτ (x + be'') = fτ x)
    (hβ : IsBool be fβ) (hγ : IsBool be fγ) (hυ : IsBool be fυ)
    (hυ' : ∀ x, fυ (x + be') = fυ x) (hυ'' : ∀ x, fυ (x + (be + be'')) = fυ x)
    (hz : ∃ z, ∀ x, fα x + fτ x + fυ x - fβ x - fβ x - fγ x = z) :
    b = k ∨ b = -k := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨h₂, k₂, hk₂, r, hr, hrf⟩ := hυ
  obtain ⟨c, d, -, u, hu, huf⟩ := hβ
  obtain ⟨f, g, hg, w, hw, hwf⟩ := hγ
  obtain ⟨z, hz⟩ := hz
  have hp' : ∀ x, p (x + be') = p x := fun x => bit_add_eq_of_eq hM1 hb hp (hα' x)
  have hp'' : ∀ x, p (x + be'') = p x := fun x => bit_add_eq_of_eq hM1 hb hp (hα'' x)
  have hq'' : ∀ x, q (x + be'') = q x := fun x => bit_add_eq_of_eq hM1 hk hq (hτ'' x)
  have hq' : ∀ x, q (x + be') = !q x := by
    intro x
    have e : x + be' + (be + be') = x + be := by
      calc x + be' + (be + be') = x + be + (be' + be') := by abel
        _ = x + be := by rw [be'_add_be', add_zero]
    rw [← bit_add_eq_of_eq hM1 hk hq (hτ' (x + be')), e, hqf]
  have hr' : ∀ x, r (x + be') = r x := fun x => bit_add_eq_of_eq hM1 hk₂ hr (hυ' x)
  have hr'' : ∀ x, r (x + be'') = !r x := by
    intro x
    have e : x + be'' + (be + be'') = x + be := by
      calc x + be'' + (be + be'') = x + be + (be'' + be'') := by abel
        _ = x + be := by rw [be''_add_be'', add_zero]
    rw [← bit_add_eq_of_eq hM1 hk₂ hr (hυ'' (x + be'')), e, hrf]
  -- flipping each bit separately
  have fp : ∀ x, p (x + be + be' + be'') = !p x ∧ q (x + be + be' + be'') = q x ∧
      r (x + be + be' + be'') = r x := by
    intro x
    simp only [hp', hp'', hpf, hq', hq'', hqf, hr', hr'', hrf, Bool.not_not, and_self]
  obtain ⟨x₀, hp₀, hq₀, hr₀⟩ : ∃ x₀, p x₀ = false ∧ q x₀ = false ∧ r x₀ = false := by
    obtain ⟨y₁, h₁p, h₁q, h₁r⟩ : ∃ y, p y = false ∧ q y = q 0 ∧ r y = r 0 := by
      cases h0 : p 0
      · exact ⟨0, h0, rfl, rfl⟩
      · exact ⟨0 + be + be' + be'', by rw [(fp 0).1, h0]; rfl, (fp 0).2.1, (fp 0).2.2⟩
    obtain ⟨y₂, h₂p, h₂q, h₂r⟩ : ∃ y, p y = false ∧ q y = false ∧ r y = r 0 := by
      cases h0 : q y₁
      · exact ⟨y₁, h₁p, h0, h₁r⟩
      · exact ⟨y₁ + be', by rw [hp', h₁p], by rw [hq', h0]; rfl, by rw [hr', h₁r]⟩
    cases h0 : r y₂
    · exact ⟨y₂, h₂p, h₂q, h0⟩
    · exact ⟨y₂ + be'', by rw [hp'', h₂p], by rw [hq'', h₂q], by rw [hr'', h0]; rfl⟩
  set ℓ := a + h + h₂ - c - c - f - z with hℓ
  have hval : ∀ x, ℓ + b * (if p x then 1 else 0) + k * (if q x then 1 else 0) +
      k₂ * (if r x then 1 else 0) = 2 * (d * (if u x then 1 else 0)) +
        g * (if w x then 1 else 0) := by
    intro x
    have := hz x
    rw [hp, hq, hr, hu, hw] at this
    linear_combination this
  have v₀ := hval x₀
  have v₀' := hval (x₀ + be)
  have v₁ := hval (x₀ + be + be' + be'')
  have v₂ := hval (x₀ + be')
  have v₃ := hval (x₀ + be'')
  rw [hp₀, hq₀, hr₀] at v₀
  rw [hpf, hqf, hrf, huf, hwf, hp₀, hq₀, hr₀] at v₀'
  rw [(fp x₀).1, (fp x₀).2.1, (fp x₀).2.2, hp₀, hq₀, hr₀] at v₁
  rw [hp', hq', hr', hp₀, hq₀, hr₀] at v₂
  rw [hp'', hq'', hr'', hp₀, hq₀, hr₀] at v₃
  simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
    at v₀ v₀' v₁ v₂ v₃
  have hs : (ℓ + b) + (ℓ + k) + (ℓ + k₂) - ℓ = 2 * d + g := by
    cases hu₀ : u x₀ <;> cases hw₀ : w x₀ <;>
      simp only [hu₀, hw₀, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one,
        mul_zero, add_zero, zero_add] at v₀ v₀' <;>
      linear_combination v₀ + v₀'
  have key := odd_step_eq_or_eq_neg hM (s₀ := ℓ) (s₁ := ℓ + b) (s₂ := ℓ + k) (s₃ := ℓ + k₂)
    (d := d) hg (by simpa using hb) (by simpa using hk) (by simpa using hk₂)
    (v₀ ▸ two_mul_d_add_mem _ _) (v₁ ▸ two_mul_d_add_mem _ _) (v₂ ▸ two_mul_d_add_mem _ _)
    (v₃ ▸ two_mul_d_add_mem _ _) hs
  simpa using key

/-- A solution of `P*` restricts to a compatible boolean tuple (the second half of the proof of
Proposition 6.5). -/
theorem compatibleBoolean_of_compatAux (hM : 2 ≤ M) {α : BGroup → W → ZMod (2 ^ M)}
    {B : BGroup → CompatAuxK W M} (h : CompatAux (fun x => (α x, B x))) : CompatibleBoolean α := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hA, hA', hA'', hB, hC, hT, hT', hT'', hU, hU', hU'', hL⟩ := h
  simp only [IsBool] at hA
  choose a b hb p hp hpf using hA
  obtain ⟨h₀, k, hk, q, hq, hqf⟩ := hT
  have key : ∀ i, b i = k ∨ b i = -k := fun i =>
    step_eq_or_eq_neg hM (hb i) hk (hp i) (hpf i) (fun x => congrFun (hA' x) i)
      (fun x => congrFun (hA'' x) i) hq hqf hT' hT'' (hB i) (hC i) hU hU' hU'' (hL i)
  have hp' : ∀ i x, p i (x + be') = p i x := fun i x =>
    bit_add_eq_of_eq hM1 (hb i) (hp i) (congrFun (hA' x) i)
  have hp'' : ∀ i x, p i (x + be'') = p i x := fun i x =>
    bit_add_eq_of_eq hM1 (hb i) (hp i) (congrFun (hA'' x) i)
  classical
  refine ⟨fun i => if b i = k then a i else a i - k, k,
    fun x i => if b i = k then p i x else !p i x, hk, ?_, ?_, ?_, ?_⟩
  · intro x i
    rw [hp i x]
    by_cases hbi : b i = k
    · simp [hbi]
    · have hbi' : b i = -k := (key i).resolve_left hbi
      rw [hbi']
      cases hpx : p i x <;> simp [hbi, hpx]
      ring
  · intro x i
    by_cases hbi : b i = k <;> simp [hbi, hpf]
  · intro x; funext i
    by_cases hbi : b i = k <;> simp [hbi, hp']
  · intro x; funext i
    by_cases hbi : b i = k <;> simp [hbi, hp'']

/-- `CompatibleBoolean` is the existential projection of `P*`. -/
theorem compatibleBoolean_iff_exists_compatAux (hM : 2 ≤ M) (α : BGroup → W → ZMod (2 ^ M)) :
    CompatibleBoolean α ↔ ∃ B : BGroup → CompatAuxK W M, CompatAux (fun x => (α x, B x)) :=
  ⟨fun ⟨_, _, _, h⟩ => exists_compatAux_of_rep h,
    fun ⟨_, h⟩ => compatibleBoolean_of_compatAux hM h⟩

/-- **Expressing multiple compatible boolean functions** (Proposition 6.5), for any finite
index type `W` and `M ≥ 2`: the compatible boolean property of tuples of functions
`ℤ² × (ℤ/2ℤ)³ → ℤ/2^Mℤ` is weakly expressible. -/
theorem weaklyExpressible_compatibleBoolean [Finite W] (hM : 2 ≤ M) :
    WeaklyExpressible (CompatibleBoolean (W := W) (M := M)) :=
  (weaklyExpressible_compatAux hM).exists_snd.congr fun α =>
    (compatibleBoolean_iff_exists_compatAux hM α).symm

end BooleanLib

namespace BooleanLib

/-! ### Boolean periodized permutations (Proposition 6.9) -/

/-- Equation (6.10): `⊎_{j < 2^n} (α (x + j v) + (2ℤ/2^Mℤ)ⁿ) = (ℤ/2^Mℤ)ⁿ`. -/
def eqPerm (hM : 1 ≤ M) (n : ℕ) (v : BGroup) : FunEq BGroup (Fin n → ZMod (2 ^ M)) :=
  ⟨2 ^ n, fun j => (j : ℕ) • v, fun _ => {y | ∀ i, par hM (y i) = 0}⟩

/-- `u = c + [t]` in `ℤ/2ℤ` exactly when `t` records whether `u ≠ c`. -/
theorem zmod_two_sub_add_ind_eq_zero_iff (u c : ZMod 2) (t : Bool) :
    u - (c + (if t then 1 else 0)) = 0 ↔ t = decide (u ≠ c) := by
  revert u c t; decide

/-- For a compatible boolean tuple, (6.10) says that the normalized values along
`x, x + v, …, x + (2^n - 1) v` run through `{0, 1}ⁿ` bijectively. -/
theorem eqPerm_holds_iff (hM : 1 ≤ M) {n : ℕ} {v : BGroup} {α : BGroup → Fin n → ZMod (2 ^ M)}
    {a : Fin n → ZMod (2 ^ M)} {b : ZMod (2 ^ M)} {β : BGroup → Fin n → Bool}
    (h : CompatibleBooleanRep α a b β) :
    (eqPerm hM n v).Holds α ↔
      ∀ x, Function.Bijective (fun j : Fin (2 ^ n) => β (x + (j : ℕ) • v)) := by
  obtain ⟨hb, hα, -, -, -⟩ := h
  let T : (Fin n → ZMod (2 ^ M)) → Fin n → Bool := fun y i => decide (par hM (y i) ≠ par hM (a i))
  have hT : ∀ x y j, (y - α (x + (eqPerm hM n v).shift j) ∈ (eqPerm hM n v).E j) ↔
      β (x + (j : ℕ) • v) = T y := by
    intro x y j
    simp only [eqPerm, Set.mem_ofPred_eq, Pi.sub_apply, map_sub, hα, par_add_mul_ind hM hb,
      zmod_two_sub_add_ind_eq_zero_iff, funext_iff, T]
  have hTs : ∀ t, ∃ y, T y = t := fun t =>
    ⟨fun i => a i + (if t i then 1 else 0), by
      funext i
      cases ht : t i <;> simp [T, ht]⟩
  simp only [FunEq.Holds, hT, Function.bijective_iff_existsUnique]
  constructor
  · intro H x t
    obtain ⟨y, rfl⟩ := hTs t
    exact H x y
  · intro H x y
    exact H x (T y)

end BooleanLib

namespace BooleanLib

/-! ### Symmetric boolean constraints (Proposition 6.7) -/

open Finset

/-- The homomorphism `(α, δ) ↦ (α, δ)` from `(W → H) × (B → H)` to `W ⊕ B → H`. -/
def sumHom (W B H : Type) [AddCommGroup H] : (W → H) × (B → H) →+ (W ⊕ B → H) where
  toFun p := Sum.elim p.1 p.2
  map_zero' := by funext v; cases v <;> rfl
  map_add' p q := by funext v; cases v <;> rfl

/-- The homomorphism `sumHom` is surjective. -/
theorem sumHom_surjective (W B H : Type) [AddCommGroup H] :
    Function.Surjective (sumHom W B H) := fun f =>
  ⟨(fun i => f (.inl i), fun j => f (.inr j)), by funext v; cases v <;> rfl⟩

/-- The auxiliary index type of the proof of Proposition 6.7: for every excluded pattern `ε`,
`|W| - 2` auxiliary boolean functions. -/
abbrev OmegaAuxIdx (W : Type) [Fintype W] : Type := (W → Bool) × Fin (Fintype.card W - 2)

variable [Fintype W]

/-- The linear form `(α, δ) ↦ ∑ᵢ (-1)^{εᵢ} αᵢ - ∑ⱼ δ_{ε, j}` of the proof of Proposition 6.7. -/
def psiHom (ε : W → Bool) : (W → ZMod (2 ^ M)) × (OmegaAuxIdx W → ZMod (2 ^ M)) →+ ZMod (2 ^ M) :=
  AddMonoidHom.mk' (fun p => ∑ i, (if ε i then -1 else 1) * p.1 i - ∑ j, p.2 (ε, j)) (by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel)

/-- The property `P_Ω*` of the proof of Proposition 6.7: the combined tuple `(α, δ)` is
compatible boolean, and for every `ε ∉ Ω` the linear form `psiHom ε` is constant. -/
def OmegaAux (Ω : Set (W → Bool))
    (F : BGroup → (W → ZMod (2 ^ M)) × (OmegaAuxIdx W → ZMod (2 ^ M))) : Prop :=
  CompatibleBoolean (fun x => sumHom W (OmegaAuxIdx W) (ZMod (2 ^ M)) (F x)) ∧
    ∀ ε, ε ∉ Ω → ∃ z, ∀ x, psiHom ε (F x) = z

/-- The property `P_Ω*` of the proof of Proposition 6.7 is weakly expressible, by
Proposition 6.5, Corollary 5.5 and Lemma 4.22. -/
theorem weaklyExpressible_omegaAux (hM : 2 ≤ M) (Ω : Set (W → Bool)) :
    WeaklyExpressible (OmegaAux (M := M) Ω) :=
  (((weaklyExpressible_compatibleBoolean (W := W ⊕ OmegaAuxIdx W) hM).comp_surjective _
    (sumHom_surjective W (OmegaAuxIdx W) (ZMod (2 ^ M)))).and
    (weaklyExpressible_forall fun ε => weaklyExpressible_imp _
      (expressible_const_comp (G := BGroup) (psiHom ε)).weaklyExpressible)).congr
    fun _ => Iff.rfl

/-- The signed sum of a boolean tuple: `∑ᵢ (-1)^{εᵢ} (aᵢ + b [tᵢ])` is a constant plus `b` times
the Hamming distance from `t` to `ε`. -/
theorem sum_sign_mul (ε : W → Bool) (a : W → ZMod (2 ^ M)) (b : ZMod (2 ^ M)) (t : W → Bool) :
    ∑ i, (if ε i then -1 else 1) * (a i + b * (if t i then 1 else 0)) =
      ∑ i, ((if ε i then -1 else 1) * a i - (if ε i then b else 0)) +
        b * (#{i | t i ≠ ε i} : ℕ) := by
  rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ε i <;> cases t i <;> simp
  ring

/-- A sum of boolean values `cⱼ + b [tⱼ]` is a constant plus `b` times the number of set
bits. -/
theorem sum_add_mul_ind {ι : Type} [Fintype ι] (c : ι → ZMod (2 ^ M)) (b : ZMod (2 ^ M))
    (t : ι → Bool) :
    ∑ j, (c j + b * (if t j then 1 else 0)) = ∑ j, c j + b * (#{j | t j = true} : ℕ) := by
  rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The value of `psiHom ε` on a compatible boolean combined tuple. -/
theorem psiHom_eq {α : BGroup → W → ZMod (2 ^ M)} {δ : BGroup → OmegaAuxIdx W → ZMod (2 ^ M)}
    {aV : W ⊕ OmegaAuxIdx W → ZMod (2 ^ M)} {b : ZMod (2 ^ M)}
    {βV : BGroup → W ⊕ OmegaAuxIdx W → Bool}
    (hα : ∀ x v, sumHom W (OmegaAuxIdx W) (ZMod (2 ^ M)) (α x, δ x) v =
      aV v + b * (if βV x v then 1 else 0)) (ε : W → Bool) (x : BGroup) :
    psiHom ε (α x, δ x) =
      (∑ i, ((if ε i then -1 else 1) * aV (.inl i) - (if ε i then b else 0)) -
        ∑ j, aV (.inr (ε, j))) +
      b * ((#{i | βV x (.inl i) ≠ ε i} : ℕ) - (#{j | βV x (.inr (ε, j)) = true} : ℕ)) := by
  have h1 : ∀ i, α x i = aV (.inl i) + b * (if βV x (.inl i) then 1 else 0) :=
    fun i => hα x (.inl i)
  have h2 : ∀ j, δ x j = aV (.inr j) + b * (if βV x (.inr j) then 1 else 0) :=
    fun j => hα x (.inr j)
  simp only [psiHom, AddMonoidHom.mk'_apply, h1, h2]
  rw [sum_sign_mul, sum_add_mul_ind (fun j => aV (.inr (ε, j))) b (fun j => βV x (.inr (ε, j)))]
  ring

/-- `psiHom_eq` for a combined tuple given by its two parts. -/
theorem psiHom_eq_elim {α : BGroup → W → ZMod (2 ^ M)}
    {δ : BGroup → OmegaAuxIdx W → ZMod (2 ^ M)} {a₁ : W → ZMod (2 ^ M)}
    {a₂ : OmegaAuxIdx W → ZMod (2 ^ M)} {b : ZMod (2 ^ M)} {β₁ : BGroup → W → Bool}
    {β₂ : BGroup → OmegaAuxIdx W → Bool}
    (hα : ∀ x v, sumHom W (OmegaAuxIdx W) (ZMod (2 ^ M)) (α x, δ x) v =
      Sum.elim a₁ a₂ v + b * (if Sum.elim (β₁ x) (β₂ x) v then 1 else 0))
    (ε : W → Bool) (x : BGroup) :
    psiHom ε (α x, δ x) =
      (∑ i, ((if ε i then -1 else 1) * a₁ i - (if ε i then b else 0)) - ∑ j, a₂ (ε, j)) +
      b * ((#{i | β₁ x i ≠ ε i} : ℕ) - (#{j | β₂ x (ε, j) = true} : ℕ)) :=
  psiHom_eq (βV := fun x => Sum.elim (β₁ x) (β₂ x)) hα ε x

/-- A solution of `P_Ω*` restricts to a tuple with property `P_Ω` (the converse half of the
proof of Proposition 6.7). -/
theorem propOmega_of_omegaAux [Nonempty W] (hM : 2 * Fintype.card W + 4 < 2 ^ M)
    {Ω : Set (W → Bool)} {α : BGroup → W → ZMod (2 ^ M)}
    {δ : BGroup → OmegaAuxIdx W → ZMod (2 ^ M)} (h : OmegaAux Ω (fun x => (α x, δ x))) :
    PropOmega Ω α := by
  obtain ⟨⟨aV, b, βV, hb, hα, hf, h', h''⟩, hcon⟩ := h
  refine ⟨fun i => aV (.inl i), b, fun x i => βV x (.inl i),
    ⟨hb, fun x i => hα x (.inl i), fun x i => hf x (.inl i),
      fun x => funext fun i => congrFun (h' x) (.inl i),
      fun x => funext fun i => congrFun (h'' x) (.inl i)⟩, fun x => ?_⟩
  by_contra hx
  set ε : W → Bool := fun i => βV x (.inl i) with hε
  obtain ⟨z, hz⟩ := hcon ε hx
  have e := (hz x).trans (hz (x + be)).symm
  rw [psiHom_eq hα, psiHom_eq hα] at e
  have e2 := mul_left_cancel_of_odd hb (add_left_cancel e)
  have hs0 : #{i | βV x (.inl i) ≠ ε i} = 0 := by simp [ε]
  have hs1 : #{i | βV (x + be) (.inl i) ≠ ε i} = Fintype.card W := by
    simp [hf, ε]
  set t₀ := #{j | βV x (.inr (ε, j)) = true} with ht₀
  set t₁ := #{j | βV (x + be) (.inr (ε, j)) = true} with ht₁
  have ht : t₁ + t₀ = Fintype.card W - 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card W - 2))))
      (fun j => βV x (.inr (ε, j)) = true)
    simp only [card_univ, Fintype.card_fin] at this
    have e1 : t₁ = #{j | ¬βV x (.inr (ε, j)) = true} := by simp [ht₁, hf]
    omega
  have ht₀le : t₀ ≤ Fintype.card W - 2 := by omega
  rw [hs0, hs1] at e2
  have e3 : ((t₁ : ℕ) : ZMod (2 ^ M)) = ((Fintype.card W + t₀ : ℕ) : ZMod (2 ^ M)) := by
    push_cast
    linear_combination e2
  rw [ZMod.natCast_eq_natCast_iff' _ _ (2 ^ M), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e3
  have hW : 0 < Fintype.card W := Fintype.card_pos
  omega

/-- The bit pattern of the auxiliary functions in the proof of Proposition 6.7: at a point `x`
whose `e`-coordinate is `0`, the first `s - 1` bits are set, where `s` is the Hamming distance
from the normalized values at `x` to `ε`; at `x + e` the pattern is complemented. -/
def omegaBit (β : BGroup → W → Bool) (x : BGroup) (q : OmegaAuxIdx W) : Bool :=
  if x.2.2.1 = 0 then decide (q.2.val < #{i | β x i ≠ q.1 i} - 1)
  else !decide (q.2.val < #{i | β (x + be) i ≠ q.1 i} - 1)

/-- Translating twice by `e` is the identity. -/
theorem add_be_add_be (x : BGroup) : x + be + be = x := by
  rw [add_assoc, be_add_be, add_zero]

/-- The auxiliary bits of the proof of Proposition 6.7 flip along `e`. -/
theorem omegaBit_add_be (β : BGroup → W → Bool) (x : BGroup) (q : OmegaAuxIdx W) :
    omegaBit β (x + be) q = !omegaBit β x q := by
  have e1 : (x + be).2.2.1 = x.2.2.1 + 1 := rfl
  rcases zmod_two_eq_zero_or_one x.2.2.1 with h0 | h0
  · have : (x + be).2.2.1 ≠ 0 := by rw [e1, h0]; decide
    simp only [omegaBit, this, h0, add_be_add_be, ↓reduceIte]
  · have : (x + be).2.2.1 = 0 := by rw [e1, h0]; rfl
    simp only [omegaBit, this, h0, ↓reduceIte, one_ne_zero, Bool.not_not]

/-- The auxiliary bits of the proof of Proposition 6.7 are invariant along any `v` with
zero `e`-coordinate along which `β` is invariant. -/
theorem omegaBit_add_of_inv (β : BGroup → W → Bool) {v : BGroup} (hv : v.2.2.1 = 0)
    (hβ : ∀ x, β (x + v) = β x) (x : BGroup) (q : OmegaAuxIdx W) :
    omegaBit β (x + v) q = omegaBit β x q := by
  have e1 : (x + v).2.2.1 = x.2.2.1 := by
    change x.2.2.1 + v.2.2.1 = x.2.2.1
    rw [hv, add_zero]
  simp only [omegaBit, e1, hβ, add_right_comm x v be]

/-- A tuple with property `P_Ω` lifts to a solution of `P_Ω*` (the first half of the proof of
Proposition 6.7). -/
theorem exists_omegaAux_of_propOmega {Ω : Set (W → Bool)}
    (hΩ : ∀ y ∈ Ω, (fun i => !y i) ∈ Ω) {α : BGroup → W → ZMod (2 ^ M)}
    (h : PropOmega Ω α) : ∃ δ : BGroup → OmegaAuxIdx W → ZMod (2 ^ M),
      OmegaAux Ω (fun x => (α x, δ x)) := by
  obtain ⟨a, b, β, ⟨hb, hα, hf, h', h''⟩, hΩx⟩ := h
  have hrep : ∀ x v, sumHom W (OmegaAuxIdx W) (ZMod (2 ^ M))
      (α x, fun q => b * (if omegaBit β x q then 1 else 0)) v =
      Sum.elim a 0 v + b * (if Sum.elim (β x) (omegaBit β x) v then 1 else 0) := by
    intro x v
    cases v with
    | inl i => exact hα x i
    | inr q => exact (zero_add _).symm
  refine ⟨fun x q => b * (if omegaBit β x q then 1 else 0),
    ⟨Sum.elim a 0, b, fun x => Sum.elim (β x) (omegaBit β x), hb, hrep, ?_, ?_, ?_⟩, ?_⟩
  · intro x v
    cases v with
    | inl i => exact hf x i
    | inr q => exact omegaBit_add_be β x q
  · intro x; funext v
    cases v with
    | inl i => exact congrFun (h' x) i
    | inr q => exact omegaBit_add_of_inv β rfl h' x q
  · intro x; funext v
    cases v with
    | inl i => exact congrFun (h'' x) i
    | inr q => exact omegaBit_add_of_inv β rfl h'' x q
  · intro ε hε
    refine ⟨∑ i, ((if ε i then -1 else 1) * a i - (if ε i then b else 0)) + b, fun x => ?_⟩
    rw [psiHom_eq_elim hrep ε x]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    -- the Hamming distance stays strictly between `0` and `|W|`
    have hbd : ∀ y, 1 ≤ #{i | β y i ≠ ε i} ∧ #{i | β y i ≠ ε i} ≤ Fintype.card W - 1 := by
      intro y
      have hle : #{i | β y i ≠ ε i} ≤ Fintype.card W := (card_filter_le _ _).trans (by simp)
      constructor
      · by_contra h0
        have h0 : #{i | β y i ≠ ε i} = 0 := by omega
        rw [card_eq_zero, filter_eq_empty_iff] at h0
        exact hε (by convert hΩx y using 1; funext i; exact (not_not.1 (h0 (mem_univ i))).symm)
      · by_contra h0
        have h0 : #{i | β y i ≠ ε i} = #(univ : Finset W) := by simp only [card_univ]; omega
        rw [card_filter_eq_iff] at h0
        apply hε
        convert hΩ _ (hΩx y) using 1
        funext i
        have := h0 i (mem_univ i)
        revert this
        cases β y i <;> cases ε i <;> simp
    have hflip : #{i | β (x + be) i ≠ ε i} = Fintype.card W - #{i | β x i ≠ ε i} := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset W))
        (fun i => β x i ≠ ε i)
      simp only [card_univ, not_not] at this
      have e : #{i | β (x + be) i ≠ ε i} = #{i | β x i = ε i} := by
        congr 1
        ext i
        simp only [hf, mem_filter, mem_univ, true_and]
        cases β x i <;> cases ε i <;> simp
      omega
    have hcount : #{j | omegaBit β x (ε, j) = true} = #{i | β x i ≠ ε i} - 1 := by
      have hb1 := hbd x
      have hb2 := hbd (x + be)
      by_cases h0 : x.2.2.1 = 0
      · simp only [omegaBit, h0, ↓reduceIte, decide_eq_true_eq]
        rw [Fin.card_filter_val_lt]
        omega
      · simp only [omegaBit, h0, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        have := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset (Fin (Fintype.card W - 2))))
          (fun j : Fin (Fintype.card W - 2) => j.val < #{i | β (x + be) i ≠ ε i} - 1)
        simp only [card_univ, Fintype.card_fin, not_lt, Fin.card_filter_val_lt] at this
        omega
    have hb1 := (hbd x).1
    simp only [hcount]
    rw [Nat.cast_sub hb1]
    push_cast
    ring

end BooleanLib

/-- The normalization of a compatible boolean tuple is unique up to the global reflection
`β ↦ ¬β`. -/
theorem CompatibleBooleanRep.eq_or_eq_not (hM : 2 ≤ M)
    {α : BGroup → W → ZMod (2 ^ M)} {a a' : W → ZMod (2 ^ M)} {b b' : ZMod (2 ^ M)}
    {β β' : BGroup → W → Bool} (h : CompatibleBooleanRep α a b β)
    (h' : CompatibleBooleanRep α a' b' β') : β' = β ∨ β' = fun x i => !β x i := by
  obtain ⟨hb, hα, hf, -, -⟩ := h
  obtain ⟨-, hα', hf', -, -⟩ := h'
  have hcase : ∀ x i, (β' x i = β x i ∧ b' = b) ∨ (β' x i = !β x i ∧ b' = -b) := by
    intro x i
    have E₁ := (hα x i).symm.trans (hα' x i)
    have E₂ := (hα (x + be) i).symm.trans (hα' (x + be) i)
    rw [hf, hf'] at E₂
    cases h₁ : β x i <;> cases h₂ : β' x i <;>
      simp only [h₁, h₂, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        mul_one, mul_zero, add_zero] at E₁ E₂ <;>
      simp only [Bool.not_true, Bool.not_false, true_and, false_and, or_false, false_or,
        reduceCtorEq] <;>
      first | linear_combination E₁ - E₂ | linear_combination E₂ - E₁
  by_cases hbb : b' = b
  · left
    funext x i
    rcases hcase x i with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact h₁
    · exact absurd (by linear_combination h₂ - hbb) (BooleanLib.two_mul_ne_zero_of_odd hM hb)
  · right
    funext x i
    rcases hcase x i with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · exact absurd h₂ hbb
    · exact h₁

/-- **Expressing symmetric boolean constraints** (Proposition 6.7): for a finite index type `W`,
a set `Ω ⊆ {0, 1}^W` closed under flipping every coordinate, and `M` with `2^M > 2|W| + 4`, the
property `P_Ω` of tuples of functions `ℤ² × (ℤ/2ℤ)³ → ℤ/2^Mℤ` is weakly expressible. -/
theorem weaklyExpressible_propOmega [Fintype W] (Ω : Set (W → Bool))
    (hΩ : ∀ y ∈ Ω, (fun i => !y i) ∈ Ω) (hM : 2 * Fintype.card W + 4 < 2 ^ M) :
    WeaklyExpressible (PropOmega (M := M) Ω) := by
  have hM2 : 2 ≤ M := by
    by_contra h
    have : 2 ^ M ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases isEmpty_or_nonempty W with hW | hW
  · refine ((BooleanLib.weaklyExpressible_compatibleBoolean hM2).and
      (BooleanLib.weaklyExpressible_const (∃ y, y ∈ Ω))).congr fun α => ?_
    constructor
    · rintro ⟨⟨a, b, β, h⟩, y, hy⟩
      exact ⟨a, b, β, h, fun x => by convert hy using 1⟩
    · rintro ⟨a, b, β, h, hβ⟩
      exact ⟨⟨a, b, β, h⟩, β 0, hβ 0⟩
  · exact (BooleanLib.weaklyExpressible_omegaAux hM2 Ω).exists_snd.congr fun α =>
      ⟨fun ⟨_, h⟩ => BooleanLib.propOmega_of_omegaAux hM h,
        BooleanLib.exists_omegaAux_of_propOmega hΩ⟩

/-- **Expressing a boolean periodized permutation** (Proposition 6.9): for `M ≥ 2`, every `W` and
every `v`, being a boolean periodized permutation along `v` is a weakly expressible property of
`W`-tuples of functions `ℤ² × (ℤ/2ℤ)³ → ℤ/2^Mℤ`. -/
theorem weaklyExpressible_boolPerm {W : ℕ} (v : BGroup) (hM : 2 ≤ M) :
    WeaklyExpressible (BoolPerm (W := W) (M := M) v) := by
  have hM1 : 1 ≤ M := by omega
  refine ((BooleanLib.weaklyExpressible_compatibleBoolean hM).and
    (BooleanLib.eqPerm hM1 W v).expressible.weaklyExpressible).congr fun α => ?_
  constructor
  · rintro ⟨⟨a, b, β, h⟩, hE⟩
    exact ⟨a, b, β, h, (BooleanLib.eqPerm_holds_iff hM1 h).1 hE⟩
  · rintro ⟨a, b, β, h, hB⟩
    exact ⟨⟨a, b, β, h⟩, (BooleanLib.eqPerm_holds_iff hM1 h).2 hB⟩

end MathlibExt.Combinatorics.PeriodicTiling
