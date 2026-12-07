/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring.RingNF

/-!
# Equal transvections determine their vector up to sign

Let `ω : V → V → F` satisfy scalar homogeneity in its second argument,
`ω z (c • x) = c * ω z x`, and be nondegenerate in the sense that every
nonzero `x` has some `z` with `ω z x ≠ 0`. For nonzero `a, b`, the displayed maps
`z ↦ z + ω z a • a` and `z ↦ z + ω z b • b` agree if and only if `b = a` or `b = -a`.
Agreement forces `b` to be a multiple `c • a`, and then `c² = 1`. The displayed maps are
transvections only under the further form hypotheses that make them linear; the theorem itself
is the equality criterion for the displayed maps.
-/

@[expose] public section

namespace Module

/-- For a form `ω` that is scalar-homogeneous and nondegenerate in its second argument, the
displayed maps `z ↦ z + ω z a • a` and `z ↦ z + ω z b • b` (with `a, b ≠ 0`) agree iff
`b = a` or `b = -a`. These maps are called transvections only in the specialization where
the form hypotheses make them linear. -/
theorem forall_add_smul_eq_iff_eq_or_eq_neg
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : V → V → F)
    (hω : ∀ (z : V) (c : F) (x : V), ω z (c • x) = c * ω z x)
    (hnondeg : ∀ x : V, x ≠ 0 → ∃ z : V, ω z x ≠ 0)
    (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ z : V, z + (ω z a) • a = z + (ω z b) • b) ↔
      b = a ∨ b = -a := by
  have hscalar :
      ∀ {x : V}, x ≠ 0 → Function.Injective (fun c : F => c • x) := by
    intro x hx c d hcd
    obtain ⟨z, hz⟩ := hnondeg x hx
    have heq : c * ω z x = d * ω z x := by
      rw [← hω z c x, ← hω z d x]
      exact congrArg (ω z) hcd
    have hzero : (c - d) * ω z x = 0 := by
      rw [sub_mul, heq, sub_self]
    rcases mul_eq_zero.mp hzero with hzero | hzero
    · exact sub_eq_zero.mp hzero
    · exact (hz hzero).elim
  constructor
  · intro h
    have ht : ∀ z : V, (ω z a) • a = (ω z b) • b := by
      intro z
      exact add_left_cancel (h z)
    obtain ⟨z, hzb⟩ := hnondeg b hb
    let c : F := (ω z b)⁻¹ * ω z a
    have hbc : b = c • a := by
      dsimp [c]
      calc
        b = (1 : F) • b := by simp
        _ = (((ω z b)⁻¹ * ω z b) : F) • b := by
          simp [hzb]
        _ = (ω z b)⁻¹ • ((ω z b) • b) := by
          rw [mul_smul]
        _ = (ω z b)⁻¹ • ((ω z a) • a) := by
          rw [ht z]
        _ = ((ω z b)⁻¹ * ω z a) • a := by
          rw [mul_smul]
    obtain ⟨w, hwa⟩ := hnondeg a ha
    have hw := ht w
    rw [hbc, hω w c a, smul_smul] at hw
    have hcoeff : ω w a = (c * ω w a) * c :=
      (hscalar ha) hw
    have hcc : c * c = 1 := by
      have hzero : (1 - c * c) * ω w a = 0 := by
        calc
          (1 - c * c) * ω w a =
              ω w a - (c * ω w a) * c := by ring
          _ = 0 := by
            rw [← hcoeff]
            simp
      rcases mul_eq_zero.mp hzero with hc | hu
      · exact (sub_eq_zero.mp hc).symm
      · exact (hwa hu).elim
    have hfactor : (c - 1) * (c + 1) = 0 := by
      calc
        (c - 1) * (c + 1) = c * c - 1 := by ring
        _ = 0 := by rw [hcc]; simp
    rcases mul_eq_zero.mp hfactor with hc | hc
    · left
      have hc1 : c = 1 := sub_eq_zero.mp hc
      simpa [hc1] using hbc
    · right
      have hcm1 : c = -1 := by
        calc
          c = (c + 1) - 1 := by ring
          _ = 0 - 1 := by rw [hc]
          _ = -1 := by ring
      simpa [hcm1] using hbc
  · rintro (hba | hba)
    · subst b
      intro z
      rfl
    · intro z
      rw [hba]
      have hneg : ω z (-a) = -ω z a := by
        simpa using hω z (-1 : F) a
      rw [hneg]
      simp

end Module
