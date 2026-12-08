/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.HalfPlaneIntersection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Kernel-checked regression tests for the shapes, encoding, and output of a reached tree leaf. -/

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

-- The boundary of a closed half-plane is included, not just approached.
example : (0, 3) ∈ west.carrier := by
  norm_num [west, ClosedHalfPlane.carrier, ClosedHalfPlane.value]
example : ((1 : ℝ), 0) ∉ west.carrier := by
  norm_num [west, ClosedHalfPlane.carrier, ClosedHalfPlane.value]

-- This explicit witness form is useful for the concrete unbounded examples below.
private theorem mem_recession {vs : List (ℝ × ℝ)} {v : ℝ × ℝ} :
    v ∈ HalfPlaneShape.recession vs ↔
      ∃ c : Fin vs.length → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • vs.get i := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        refine ⟨Pi.single i 1, ?_, ?_⟩
        · intro j
          by_cases h : j = i <;> simp [h]
        · simp [Pi.single_apply]
    | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨d, hd, rfl⟩ := hy
        exact ⟨c + d, fun i => add_nonneg (hc i) (hd i), by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        refine ⟨fun i => (a : ℝ) * c i, fun i => mul_nonneg a.2 (hc i), ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul]
        rfl
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (⟨c i, hc i⟩ : {r : ℝ // 0 ≤ r})
      (PointedCone.subset_hull (List.get_mem vs i))

private def axis : Vector ClosedHalfPlane 2 := #v[west, eastOf 0]

-- Opposite inequalities may give a whole line, not an empty or full-dimensional answer.
example : (HalfPlaneShape.line (0, 0) (0, 1)).carrier = ClosedHalfPlane.common axis := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [HalfPlaneShape.carrier, mem_ofPred_eq, ClosedHalfPlane.common, mem_iInter]
  constructor
  · rintro ⟨t, ht⟩ i
    have hx : x = 0 := by
      have h := congrArg Prod.fst ht
      simpa using h
    fin_cases i <;>
      norm_num [ClosedHalfPlane.carrier, ClosedHalfPlane.value, axis, west, eastOf, hx]
  · intro hi
    have a := hi 0
    have b := hi 1
    simp [ClosedHalfPlane.carrier, ClosedHalfPlane.value, axis, west, eastOf] at a b
    have hx : x = 0 := by linarith
    exact ⟨y, by simp [hx]⟩

example : ClosedHalfPlane.common (#v[west, eastOf (-1)]) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro p h
  simp only [ClosedHalfPlane.common, mem_iInter] at h
  have a := h 0
  have b := h 1
  simp [ClosedHalfPlane.carrier, ClosedHalfPlane.value, west, eastOf] at a b
  linarith

example : ClosedHalfPlane.coordinates (#v[west, eastOf (-2)]) 3 = (-1 : ℝ) := rfl
example : ClosedHalfPlane.coordinates (#v[west, eastOf (-2)]) 5 = (-2 : ℝ) := rfl
example : HalfPlaneShape.recession [] = ({0} : Set (ℝ × ℝ)) := by
  ext p
  simp [mem_recession]

example : ¬ (HalfPlaneShape.ray (0, 0) (0, 0)).IsValid 1 := by
  simp [HalfPlaneShape.IsValid]

private def westRays : List (ℝ × ℝ) := [(-1, 0), (0, 1), (0, -1)]

-- A full-dimensional half-plane has no extreme points. One anchor and three directions suffice.
private theorem westPolygonCarrier :
    (HalfPlaneShape.polygon [(0, 0)] westRays).carrier = west.carrier := by
  simp only [HalfPlaneShape.carrier, List.mem_singleton]
  change Set.image2 (· + ·) (convexHull ℝ ({0} : Set (ℝ × ℝ)))
    (HalfPlaneShape.recession westRays) = west.carrier
  rw [convexHull_singleton]
  ext p
  rcases p with ⟨x, y⟩
  have hcone : (x, y) ∈ HalfPlaneShape.recession westRays ↔ x ≤ 0 := by
    rw [mem_recession]
    change (∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧ (x, y) = ∑ i, c i • westRays.get i) ↔ x ≤ 0
    constructor
    · rintro ⟨c, hc, h⟩
      have hh := congrArg Prod.fst h
      simp [westRays, Fin.sum_univ_succ] at hh
      linarith [hc 0]
    · intro hx
      by_cases hy : 0 ≤ y
      · refine ⟨![-x, y, 0], ?_, ?_⟩
        · intro i
          fin_cases i <;> simp [hx, hy]
        · ext <;> simp [westRays, Fin.sum_univ_succ]
      · refine ⟨![-x, 0, -y], ?_, ?_⟩
        · intro i
          fin_cases i <;> simp [hx, le_of_lt (not_le.mp hy)]
        · ext <;> simp [westRays, Fin.sum_univ_succ]
  have hwest : (x, y) ∈ west.carrier ↔ x ≤ 0 := by
    simp [west, ClosedHalfPlane.carrier, ClosedHalfPlane.value]
  rw [hwest, ← hcone, Set.mem_image2]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Set.mem_singleton_iff.mp ha, zero_add] at hab
    exact hab ▸ hb
  · intro h
    exact ⟨0, Set.mem_singleton _, (x, y), h, zero_add _⟩

-- The program sees only the sign and the label can copy coordinates from the reached path.
private def probe : Program 1 0 := .branch .positive (.inl 0) (.leaf true) (.leaf false)

private def labels : Labels 1 probe := .branch (.leaf (.point (.inl 0, .inl 0))) (.leaf .empty)

example : ∃ run : probe.Evaluates (fun _ => (3 : ℝ)) Fin.elim0 true 2,
    Returns (fun _ => (3 : ℝ)) run labels (.point (3, 3)) 2 := by
  have hp : SignTest.positive.Holds (3 : ℝ) := .positive (by norm_num)
  let leafRun : (Program.leaf (n := 1) (m := 0) true).Evaluates
      (fun _ => (3 : ℝ)) Fin.elim0 true 1 := .leaf Fin.elim0 true
  exact ⟨.yes hp leafRun, .yes hp leafRun (.leaf Fin.elim0 true (.point (.inl 0, .inl 0)))⟩

example : ∃ run : probe.Evaluates (fun _ => (0 : ℝ)) Fin.elim0 false 2,
    Returns (fun _ => (0 : ℝ)) run labels .empty 0 := by
  have hn : ¬ SignTest.positive.Holds (0 : ℝ) := by
    intro h
    cases h with
    | positive h => exact (lt_irrefl _ h)
  let leafRun : (Program.leaf (n := 1) (m := 0) false).Evaluates
      (fun _ => (0 : ℝ)) Fin.elim0 false 1 := .leaf Fin.elim0 false
  exact ⟨.no hn leafRun, .no hn leafRun (.leaf Fin.elim0 false .empty)⟩

private def twice : Program 1 0 := .compute (.binary .add (.inl 0) (.inl 0)) (.leaf true)
private def twiceLabel : Labels 1 twice := .compute (.leaf (.point (.inr 0, .inl 0)))

example : ∃ run : twice.Evaluates (fun _ => (4 : ℝ)) Fin.elim0 true 2,
    Returns (fun _ => (4 : ℝ)) run twiceLabel (.point (4 + 4, 4)) 2 := by
  have add : Instruction.Evaluates (fun _ : Fin 1 => (4 : ℝ)) (Fin.elim0 : Fin 0 → ℝ)
      (.binary .add (.inl 0) (.inl 0)) (4 + 4) := .binary (.add 4 4)
  let regs : Fin 1 → ℝ := Fin.cons (4 + 4) Fin.elim0
  let leafRun : (Program.leaf (n := 1) (m := 1) true).Evaluates
      (fun _ => (4 : ℝ)) regs true 1 := .leaf regs true
  exact ⟨.compute add leafRun, .compute add leafRun (.leaf regs true (.point (.inr 0, .inl 0)))⟩

-- The polygon output tag must certify nonempty interior, not just any finite hull.
example : ¬ (HalfPlaneShape.polygon [((0 : ℝ), (0 : ℝ))] []).IsValid 1 := by
  rintro ⟨⟨p, hp⟩, -⟩
  have hr : HalfPlaneShape.recession [] = ({0} : Set (ℝ × ℝ)) := by
    ext q
    simp [mem_recession]
  have hc : (HalfPlaneShape.polygon [((0 : ℝ), (0 : ℝ))] []).carrier = {((0 : ℝ), (0 : ℝ))} := by
    simp only [HalfPlaneShape.carrier, List.mem_singleton]
    change Set.image2 (· + ·) (convexHull ℝ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)))
      (HalfPlaneShape.recession []) = _
    rw [convexHull_singleton, hr, Set.image2_singleton, add_zero]
  rw [hc] at hp
  have hp0 : p = ((0 : ℝ), (0 : ℝ)) := Set.mem_singleton_iff.mp (interior_subset hp)
  subst hp0
  have hn := mem_interior_iff_mem_nhds.mp hp
  have hcont : Filter.Tendsto (fun t : ℝ => (t, (0 : ℝ))) (nhds 0) (nhds ((0 : ℝ), (0 : ℝ))) :=
    (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_mem hn)
  have h2 := @hball (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h3 := congrArg Prod.fst (Set.mem_singleton_iff.mp h2)
  simp only at h3
  linarith

-- Degenerate segments and lines do not masquerade as one-dimensional outputs.
example : ¬ (HalfPlaneShape.segment ((1 : ℝ), (2 : ℝ)) (1, 2)).IsValid 1 := by
  simp [HalfPlaneShape.IsValid]
example : ¬ (HalfPlaneShape.line ((1 : ℝ), (2 : ℝ)) 0).IsValid 1 := by
  simp [HalfPlaneShape.IsValid]

example : ((1 : ℝ), (2 : ℝ)) ∈ (HalfPlaneShape.segment (1, 2) (3, 4)).carrier :=
  left_mem_segment ℝ _ _
example : ((1 : ℝ), (2 : ℝ)) ∈ (HalfPlaneShape.ray (1, 2) (0, 1)).carrier :=
  ⟨0, le_rfl, by simp⟩

-- The middle coordinate is the second component, rather than a copy of the first.
example : ClosedHalfPlane.coordinates (#v[west, eastOf (-2)]) 4 = (0 : ℝ) := rfl

private theorem westBoundary_mem_edges : {p : ℝ × ℝ | p.1 = 0} ∈
    HalfPlaneShape.edges west.carrier := by
  refine ⟨west, subset_rfl, ?_, (0, 0), ?_, (0, 1), ?_, ?_⟩
  · ext ⟨x, y⟩
    simp [west, ClosedHalfPlane.carrier, ClosedHalfPlane.boundary, ClosedHalfPlane.value]
  · simp
  · simp
  · simp

example : (∅ : Set (ℝ × ℝ)) ∉ HalfPlaneShape.edges west.carrier := by
  rintro ⟨_, _, _, p, hp, _⟩
  exact hp

-- The line `y = 0` cuts through the west half-plane, so this section is not an edge.
example : {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0} ∉ HalfPlaneShape.edges west.carrier := by
  rintro ⟨⟨⟨a, b⟩, c, hn⟩, hsub, heq, _⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0} := by simp
  have h1 : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0} := by norm_num
  rw [heq] at h0 h1
  have hb : ((0 : ℝ), b) ∈ west.carrier := by
    simp [west, ClosedHalfPlane.carrier, ClosedHalfPlane.value]
  have hb' := hsub hb
  simp only [Set.mem_inter_iff, ClosedHalfPlane.boundary, ClosedHalfPlane.carrier,
    ClosedHalfPlane.value, Set.mem_ofPred_eq] at h0 h1 hb'
  apply hn
  have ha : a = 0 := by linarith [h0.2, h1.2]
  have hb0 : b = 0 := by nlinarith [h0.2, hb']
  simp [ha, hb0]

-- An unbounded full-dimensional half-plane still consumes one boundary edge.
example : ¬ (HalfPlaneShape.polygon [(0, 0)] westRays).IsValid 0 := by
  rintro ⟨_, hle⟩
  rw [westPolygonCarrier] at hle
  have hpos : (1 : ℕ∞) ≤ (HalfPlaneShape.edges west.carrier).encard :=
    Set.one_le_encard_iff_nonempty.mpr ⟨_, westBoundary_mem_edges⟩
  simp at hle
  rw [hle] at hpos
  simp at hpos

-- The selected label must preserve separate coordinate positions and charge every slot.
private def polygonLabel : Labels 1 twice :=
  .compute (.leaf (.polygon [(.inr 0, .inl 0)] [(.inl 0, .inr 0), (.inr 0, .inr 0)]))
private def segmentLabel : Labels 1 twice :=
  .compute (.leaf (.segment (.inr 0, .inl 0) (.inl 0, .inr 0)))

example : ∃ run : twice.Evaluates (fun _ => (4 : ℝ)) Fin.elim0 true 2,
    Returns (fun _ => (4 : ℝ)) run polygonLabel
      (.polygon [(4 + 4, 4)] [(4, 4 + 4), (4 + 4, 4 + 4)]) 6 := by
  have add : Instruction.Evaluates (fun _ : Fin 1 => (4 : ℝ)) (Fin.elim0 : Fin 0 → ℝ)
      (.binary .add (.inl 0) (.inl 0)) (4 + 4) := .binary (.add 4 4)
  let regs : Fin 1 → ℝ := Fin.cons (4 + 4) Fin.elim0
  let leafRun : (Program.leaf (n := 1) (m := 1) true).Evaluates
      (fun _ => (4 : ℝ)) regs true 1 := .leaf regs true
  exact ⟨.compute add leafRun, .compute add leafRun
    (.leaf regs true (.polygon [(.inr 0, .inl 0)] [(.inl 0, .inr 0), (.inr 0, .inr 0)]))⟩

example : ∃ run : twice.Evaluates (fun _ => (4 : ℝ)) Fin.elim0 true 2,
    Returns (fun _ => (4 : ℝ)) run segmentLabel (.segment (4 + 4, 4) (4, 4 + 4)) 4 := by
  have add : Instruction.Evaluates (fun _ : Fin 1 => (4 : ℝ)) (Fin.elim0 : Fin 0 → ℝ)
      (.binary .add (.inl 0) (.inl 0)) (4 + 4) := .binary (.add 4 4)
  let regs : Fin 1 → ℝ := Fin.cons (4 + 4) Fin.elim0
  let leafRun : (Program.leaf (n := 1) (m := 1) true).Evaluates
      (fun _ => (4 : ℝ)) regs true 1 := .leaf regs true
  exact ⟨.compute add leafRun, .compute add leafRun
    (.leaf regs true (.segment (.inr 0, .inl 0) (.inl 0, .inr 0)))⟩

end Cslib.Algorithms.Lean.Geometry
