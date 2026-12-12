/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Rigid partitions of cyclic `2`-groups

A deterministic substitute for Lemma 3.2 of R. Greenfeld and T. Tao, *A counterexample to the
periodic tiling conjecture*, Ann. of Math. 200 (2024). A colouring `c : Γ → C` of an additive
group is *rigid* if every colour is used and every non-zero difference `h` occurs inside every
colour class: `c x = c (x + h) = m` for some `x`. The colour classes `E m = c ⁻¹' {m}` then form
a partition of `Γ` into non-empty sets with `E m ∩ (E m + h) ≠ ∅` for all `m` and all `h ≠ 0`,
which is the case `i = j` of (3.2), the only case used in the proof of Theorem 3.1.

The paper constructs the partition probabilistically. Here rigid colourings are lifted through
group extensions (the colour sets multiply), starting from an explicit `2`-colouring of `ℤ/8ℤ`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Reductions

/-- A colouring `c : Γ → C` is rigid if it is surjective and, for every `h ≠ 0` and every colour
`m`, some `x` has `c x = m` and `c (x + h) = m`. -/
def IsRigidColoring {Γ C : Type*} [AddGroup Γ] (c : Γ → C) : Prop :=
  Function.Surjective c ∧ ∀ h : Γ, h ≠ 0 → ∀ m, ∃ x, c x = m ∧ c (x + h) = m

namespace IsRigidColoring

variable {Γ C : Type*} [AddGroup Γ] {c : Γ → C}

/-- In a rigid colouring every difference, zero included, occurs inside every colour class. -/
theorem exists_pair (hc : IsRigidColoring c) (h : Γ) (m : C) :
    ∃ x, c x = m ∧ c (x + h) = m := by
  by_cases h0 : h = 0
  · obtain ⟨x, hx⟩ := hc.1 m
    exact ⟨x, hx, by rw [h0, add_zero, hx]⟩
  · exact hc.2 h h0 m

/-- Merging colours along a surjection preserves rigidity. -/
theorem comp {C' : Type*} (hc : IsRigidColoring c) {f : C → C'} (hf : Function.Surjective f) :
    IsRigidColoring (f ∘ c) := by
  refine ⟨hf.comp hc.1, fun h h0 m => ?_⟩
  obtain ⟨m', rfl⟩ := hf m
  obtain ⟨x, hx, hx'⟩ := hc.2 h h0 m'
  exact ⟨x, by simp [hx], by simp [hx']⟩

end IsRigidColoring

/-- **Lifting rigid colourings through an extension.** Let `ι : Δ → Γ` be injective and
`π : Γ → Q` surjective with `ker π = range ι`. Rigid colourings of `Δ` and of `Q` give a rigid
colouring of `Γ` with the product of the colour sets. -/
theorem IsRigidColoring.extension {Γ Δ Q C₁ C₂ : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
    [AddCommGroup Q] (ι : Δ →+ Γ) (π : Γ →+ Q) (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hex : ∀ x, π x = 0 ↔ ∃ d, ι d = x) {c₁ : Δ → C₁}
    {c₂ : Q → C₂} (h₁ : IsRigidColoring c₁) (h₂ : IsRigidColoring c₂) :
    ∃ c : Γ → C₁ × C₂, IsRigidColoring c := by
  classical
  set σ := Function.surjInv hπ with hσ
  have hπσ : ∀ q, π (σ q) = q := Function.surjInv_eq hπ
  have hδ : ∀ x, ∃ d, ι d = x - σ (π x) := fun x =>
    (hex _).1 (by rw [map_sub, hπσ, sub_self])
  let δ : Γ → Δ := fun x => Classical.choose (hδ x)
  have hιδ : ∀ x, ι (δ x) = x - σ (π x) := fun x => Classical.choose_spec (hδ x)
  have key : ∀ q d, π (σ q + ι d) = q ∧ δ (σ q + ι d) = d := by
    intro q d
    have h1 : π (σ q + ι d) = q := by
      rw [map_add, hπσ, (hex (ι d)).2 ⟨d, rfl⟩, add_zero]
    refine ⟨h1, hι ?_⟩
    rw [hιδ, h1]
    abel
  refine ⟨fun x => (c₁ (δ x), c₂ (π x)), ?_, ?_⟩
  · rintro ⟨m₁, m₂⟩
    obtain ⟨q, hq⟩ := h₂.1 m₂
    obtain ⟨d, hd⟩ := h₁.1 m₁
    obtain ⟨k1, k2⟩ := key q d
    exact ⟨σ q + ι d, by simp only [k1, k2, hd, hq]⟩
  · rintro h - ⟨m₁, m₂⟩
    obtain ⟨q, hq, hq'⟩ := h₂.exists_pair (π h) m₂
    obtain ⟨k, hk⟩ := (hex (σ q + h - σ (q + π h))).1 (by
      rw [map_sub, map_add, hπσ, hπσ]; abel)
    obtain ⟨d, hd, hd'⟩ := h₁.exists_pair k m₁
    have hsum : σ q + ι d + h = σ (q + π h) + ι (d + k) := by
      rw [map_add, hk]; abel
    obtain ⟨k1, k2⟩ := key q d
    obtain ⟨k3, k4⟩ := key (q + π h) (d + k)
    refine ⟨σ q + ι d, ?_, ?_⟩
    · simp only [k1, k2, hd, hq]
    · simp only [hsum, k3, k4, hd', hq']

/-- An explicit rigid `2`-colouring of `ℤ/8ℤ`: the colour classes `{0, 1, 2, 4}` and
`{3, 5, 6, 7}` both have every non-zero residue as a difference. -/
theorem isRigidColoring_zmod_eight :
    IsRigidColoring (fun x : ZMod 8 => decide (x ∈ ({0, 1, 2, 4} : Finset (ZMod 8)))) := by
  unfold IsRigidColoring Function.Surjective
  decide

/-- Rigid colourings of `ℤ/aℤ` and `ℤ/bℤ` give a rigid colouring of `ℤ/abℤ`. -/
theorem IsRigidColoring.zmod_mul {a b : ℕ} [NeZero a] [NeZero b] {C₁ C₂ : Type*}
    {c₁ : ZMod a → C₁} {c₂ : ZMod b → C₂} (h₁ : IsRigidColoring c₁) (h₂ : IsRigidColoring c₂) :
    ∃ c : ZMod (a * b) → C₁ × C₂, IsRigidColoring c := by
  have hab : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let ι : ZMod a →+ ZMod (a * b) :=
    ZMod.lift a ⟨zmultiplesHom _ (b : ZMod (a * b)), by
      simp only [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast]
      rw [← Nat.cast_mul, ZMod.natCast_self]⟩
  have hιval : ∀ n : ℕ, ι (n : ZMod a) = ((n * b : ℕ) : ZMod (a * b)) := by
    intro n
    have := ZMod.lift_coe a ⟨zmultiplesHom _ (b : ZMod (a * b)), by
      simp only [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast]
      rw [← Nat.cast_mul, ZMod.natCast_self]⟩ (n : ℤ)
    simp only [Int.cast_natCast] at this
    rw [this]
    simp [zsmul_eq_mul]
  let π : ZMod (a * b) →+ ZMod b :=
    (ZMod.castHom (Dvd.intro_left a rfl) (ZMod b)).toAddMonoidHom
  have hπval : ∀ n : ℕ, π (n : ZMod (a * b)) = (n : ZMod b) := by
    intro n
    exact ZMod.cast_natCast (Dvd.intro_left a rfl) n
  refine IsRigidColoring.extension ι π ?_ ?_ ?_ h₁ h₂
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← ZMod.natCast_zmod_val x, hιval, ZMod.natCast_eq_zero_iff] at hx
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (NeZero.ne b)) hx
  · intro q
    refine ⟨(q.val : ZMod (a * b)), ?_⟩
    rw [hπval, ZMod.natCast_zmod_val]
  · intro x
    constructor
    · intro hx
      rw [← ZMod.natCast_zmod_val x, hπval, ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨k, hk⟩ := hx
      refine ⟨(k : ZMod a), ?_⟩
      rw [hιval, ← ZMod.natCast_zmod_val x, hk, Nat.mul_comm k b]
    · rintro ⟨d, rfl⟩
      rw [← ZMod.natCast_zmod_val d, hιval, hπval, Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- For every `k` there is a rigid colouring of some `ℤ/2^rℤ` by `Fin k → Bool`. -/
theorem exists_isRigidColoring_pow (k : ℕ) :
    ∃ r : ℕ, ∃ c : ZMod (2 ^ r) → (Fin k → Bool), IsRigidColoring c := by
  induction k with
  | zero =>
    refine ⟨0, fun _ => Fin.elim0, fun f => ⟨0, funext fun i => i.elim0⟩, fun h h0 => ?_⟩
    exact absurd (Subsingleton.elim (α := ZMod 1) h 0) h0
  | succ k ih =>
    obtain ⟨r, c, hc⟩ := ih
    have hr : 2 ^ (r + 3) = 8 * 2 ^ r := by ring
    obtain ⟨c', hc'⟩ : ∃ c' : ZMod (2 ^ (r + 3)) → Bool × (Fin k → Bool), IsRigidColoring c' := by
      rw [hr]; exact IsRigidColoring.zmod_mul isRigidColoring_zmod_eight hc
    refine ⟨r + 3, _, hc'.comp (f := fun p => Fin.cons p.1 p.2) ?_⟩
    intro g
    exact ⟨(g 0, Fin.tail g), Fin.cons_self_tail g⟩

/-- **Rigid partition** (Greenfeld–Tao, Lemma 3.2, the diagonal case `i = j` of (3.2)): for every
`M ≥ 1` there is a rigid colouring of some `ℤ/2^rℤ` by `Fin M`. -/
theorem exists_isRigidColoring_fin {M : ℕ} (hM : 0 < M) :
    ∃ r : ℕ, ∃ c : ZMod (2 ^ r) → Fin M, IsRigidColoring c := by
  obtain ⟨r, c, hc⟩ := exists_isRigidColoring_pow M
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let e : Fin M → (Fin M → Bool) := fun i j => decide (j = i)
  have he : Function.Injective e := by
    intro i j hij
    simpa [e, eq_comm] using congrFun hij j
  exact ⟨r, _, hc.comp (Function.invFun_surjective he)⟩

end MathlibExt.Combinatorics.PeriodicTiling.Reductions
