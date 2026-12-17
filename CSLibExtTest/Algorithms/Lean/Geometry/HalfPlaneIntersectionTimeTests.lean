/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.HalfPlaneIntersectionTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Half-plane intersection tests

`MeetsSpec C program labels` is the theorem's conclusion for two half-planes: on every input,
the run of `program` returns, through `labels`, the exact intersection with a valid tag, and
its vertices and output slots number at most `C * 2 * (1 + ⌈log₂ 2⌉) = 4 C`. The theorem gives
such `C`, `program` and `labels`. Every tree meeting this specification returns the empty shape
on the disjoint half-planes `{x ≤ 0}` and `{x ≥ 1}`, and on the page's example
`{x ≤ 0} ∩ {x ≥ 0}` a line, with a nonzero direction, whose points are those of the `y`-axis.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Set AlgebraicComputationTree HalfPlaneOutput

private def west : ClosedHalfPlane := ⟨(1, 0), 0, by
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁⟩

private def eastOf (a : ℝ) : ClosedHalfPlane := ⟨(-1, 0), a, by
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁⟩

/-- `{x ≤ 0} ∩ {x ≥ 1}`. -/
private def apart : Vector ClosedHalfPlane 2 := #v[west, eastOf (-1)]

/-- `{x ≤ 0} ∩ {x ≥ 0}`. -/
private def axis : Vector ClosedHalfPlane 2 := #v[west, eastOf 0]

private theorem common_apart : ClosedHalfPlane.common apart = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro p h
  simp only [ClosedHalfPlane.common, mem_iInter] at h
  have a := h 0
  have b := h 1
  simp [ClosedHalfPlane.carrier, ClosedHalfPlane.value, apart, west, eastOf] at a b
  linarith

private theorem common_axis : ClosedHalfPlane.common axis = {p : ℝ × ℝ | p.1 = 0} := by
  ext ⟨x, y⟩
  simp only [ClosedHalfPlane.common, mem_iInter, mem_ofPred_eq]
  constructor
  · intro hi
    have a := hi 0
    have b := hi 1
    simp [ClosedHalfPlane.carrier, ClosedHalfPlane.value, axis, west, eastOf] at a b
    linarith
  · intro hx i
    fin_cases i <;> simp [ClosedHalfPlane.carrier, ClosedHalfPlane.value, axis, west, eastOf, hx]

private theorem two_mul_one_add_clog : 2 * (1 + Nat.clog 2 2) = 4 := by
  have h : Nat.clog 2 (2 ^ 1) = 1 := Nat.clog_pow 2 1 (by norm_num)
  rw [pow_one] at h
  rw [h]

/-- A valid shape with no points is the empty shape. -/
private theorem eq_empty_of_carrier {s : HalfPlaneShape ℝ} {n : ℕ} (hv : s.IsValid n)
    (hc : s.carrier = ∅) : s = .empty := by
  cases s with
  | empty => rfl
  | point p => exact absurd hc (singleton_ne_empty p)
  | segment p q =>
    have h := left_mem_segment ℝ p q
    rw [show segment ℝ p q = ∅ from hc] at h
    exact absurd h (notMem_empty p)
  | ray p v =>
    have h : p ∈ (HalfPlaneShape.ray p v).carrier := ⟨0, le_rfl, by simp⟩
    rw [hc] at h
    exact absurd h (notMem_empty p)
  | line p v =>
    have h : p ∈ (HalfPlaneShape.line p v).carrier := ⟨0, by simp⟩
    rw [hc] at h
    exact absurd h (notMem_empty p)
  | polygon ps vs =>
    obtain ⟨⟨z, hz⟩, -⟩ := hv
    rw [hc, interior_empty] at hz
    exact absurd hz (notMem_empty z)

/-- A valid shape whose points form the `y`-axis is a line. -/
private theorem eq_line_of_carrier {s : HalfPlaneShape ℝ} {n : ℕ} (hv : s.IsValid n)
    (hc : s.carrier = {p : ℝ × ℝ | p.1 = 0}) : ∃ p v, s = .line p v := by
  have mem : ∀ y : ℝ, ((0 : ℝ), y) ∈ s.carrier := fun y => by rw [hc]; simp
  cases s with
  | empty => simpa [HalfPlaneShape.carrier] using mem 0
  | point p =>
    have h0 := mem 0
    have h1 := mem 1
    simp only [HalfPlaneShape.carrier, mem_singleton_iff] at h0 h1
    rw [← h1] at h0
    simp at h0
  | segment p q =>
    obtain ⟨a, b, ha, hb, hab, h⟩ := mem (|p.2| + |q.2| + 1)
    have h2 := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
    have h3 : a * p.2 ≤ a * |p.2| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
    have h4 : b * q.2 ≤ b * |q.2| := mul_le_mul_of_nonneg_left (le_abs_self _) hb
    have h5 : a * |p.2| ≤ |p.2| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have h6 : b * |q.2| ≤ |q.2| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    linarith
  | ray p v =>
    -- The points one unit above and below the origin of the ray would need opposite directions.
    obtain ⟨t₁, ht₁, h₁⟩ := mem (p.2 + 1)
    obtain ⟨t₂, ht₂, h₂⟩ := mem (p.2 - 1)
    have e₁ := congrArg Prod.snd h₁
    have e₂ := congrArg Prod.snd h₂
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    have a₁ : t₁ * v.2 = 1 := by linarith
    have a₂ : t₂ * v.2 = -1 := by linarith
    have a₃ : t₁ * t₂ * (v.2 * v.2) = -1 := by
      rw [show t₁ * t₂ * (v.2 * v.2) = (t₁ * v.2) * (t₂ * v.2) by ring, a₁, a₂]
      ring
    linarith [mul_nonneg (mul_nonneg ht₁ ht₂) (mul_self_nonneg v.2)]
  | line p v => exact ⟨p, v, rfl⟩
  | polygon ps vs =>
    obtain ⟨⟨z, hz⟩, -⟩ := hv
    have hax : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨x, y⟩
      simp
    rw [hc, hax, interior_prod_eq, interior_singleton, empty_prod] at hz
    exact absurd hz (notMem_empty z)

/-- The theorem's conclusion for two half-planes, for a constant `C`, a tree `program` and leaf
labels `labels`: on every input, the run returns the exact intersection with a valid tag, and its
vertices and output slots number at most `C * 2 * (1 + ⌈log₂ 2⌉)`. -/
private def MeetsSpec (C : ℕ) (program : Program (3 * 2) 0) (labels : Labels (3 * 2) program) :
    Prop :=
  ∀ input : Vector ClosedHalfPlane 2,
    ∃ (b : Bool) (steps slots : ℕ) (shape : HalfPlaneShape ℝ)
      (run : program.Evaluates (ClosedHalfPlane.coordinates input) Fin.elim0 b steps),
      Returns (ClosedHalfPlane.coordinates input) run labels shape slots ∧
        shape.carrier = ClosedHalfPlane.common input ∧ shape.IsValid 2 ∧
        steps + slots ≤ C * 2 * (1 + Nat.clog 2 2)

/-- The theorem gives a constant, a tree and labels meeting the specification. -/
example : ∃ (C : ℕ) (program : Program (3 * 2) 0) (labels : Labels (3 * 2) program),
    MeetsSpec C program labels := by
  obtain ⟨C, hC⟩ := exists_halfPlaneIntersection_nlogn
  exact ⟨C, hC 2 (by norm_num)⟩

/-- Every tree meeting the specification returns the empty shape on `{x ≤ 0} ∩ {x ≥ 1}`, with at
most `4 C` vertices and slots. -/
example (C : ℕ) (program : Program (3 * 2) 0) (labels : Labels (3 * 2) program)
    (h : MeetsSpec C program labels) :
    ∃ (b : Bool) (steps slots : ℕ)
      (run : program.Evaluates (ClosedHalfPlane.coordinates apart) Fin.elim0 b steps),
      Returns (ClosedHalfPlane.coordinates apart) run labels .empty slots ∧
        steps + slots ≤ 4 * C := by
  obtain ⟨b, steps, slots, shape, run, hret, hcar, hval, hcost⟩ := h apart
  obtain rfl := eq_empty_of_carrier hval (hcar.trans common_apart)
  refine ⟨b, steps, slots, run, hret, ?_⟩
  rw [mul_assoc, two_mul_one_add_clog] at hcost
  linarith

/-- Every tree meeting the specification returns, on the page's example `{x ≤ 0} ∩ {x ≥ 0}`, a
line with a nonzero direction whose points are those of the `y`-axis, with at most `4 C` vertices
and slots. -/
example (C : ℕ) (program : Program (3 * 2) 0) (labels : Labels (3 * 2) program)
    (h : MeetsSpec C program labels) :
    ∃ (b : Bool) (steps slots : ℕ) (p v : ℝ × ℝ)
      (run : program.Evaluates (ClosedHalfPlane.coordinates axis) Fin.elim0 b steps),
      Returns (ClosedHalfPlane.coordinates axis) run labels (.line p v) slots ∧ v ≠ 0 ∧
        (HalfPlaneShape.line p v).carrier = {q : ℝ × ℝ | q.1 = 0} ∧ steps + slots ≤ 4 * C := by
  obtain ⟨b, steps, slots, shape, run, hret, hcar, hval, hcost⟩ := h axis
  rw [common_axis] at hcar
  obtain ⟨p, v, rfl⟩ := eq_line_of_carrier hval hcar
  refine ⟨b, steps, slots, p, v, run, hret, hval, hcar, ?_⟩
  rw [mul_assoc, two_mul_one_add_clog] at hcost
  linarith

end Cslib.Algorithms.Lean.Geometry
