/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.CharacteristicRecognition
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.UnitInterval
import Mathlib.Order.Interval.Set.Infinite

/-! # Tests of CW recognition, including the necessity of closure finiteness -/

open Set Function Metric Topology Topology.CWComplex.Characteristic
noncomputable section
namespace MathlibExtTest.CharacteristicRecognition

-- Give a disk one top cell and one vertex for EVERY point of its boundary.
private abbrev Rim (k : ℕ) := {x : Disk (k + 1) // x.val ∈ sphere 0 1}
private inductive Label (k : ℕ) : ℕ → Type
  | vertex (x : Rim k) : Label k 0
  | face : Label k (k + 1)
private def disks (k : ℕ) : ∀ n, Label k n → C(Disk n, Disk (k + 1))
  | _, .vertex x => .const _ x.val
  | _, .face => .id _
private def center : Interior 0 := ⟨0, by simp⟩

private theorem disjointInteriors (k : ℕ) :
    (univ : Set (Σ n, Label k n)).PairwiseDisjoint
      fun i ↦ range (interiorMap (disks k i.1 i.2)) := by
  rintro ⟨_, a⟩ _ ⟨_, b⟩ _ h
  rw [Function.onFun, disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  cases a with
  | vertex v => cases b with
    | vertex w => exact h (by obtain rfl : w = v := Subtype.ext e; rfl)
    | face => exact (ne_of_lt (mem_ball.mp y.2)) ((congrArg (fun z : Disk _ ↦ dist z.val 0) e).trans
        (mem_sphere.mp v.2))
  | face => cases b with
    | vertex w =>
      exact (ne_of_lt (mem_ball.mp x.2))
        ((congrArg (fun z : Disk _ ↦ dist z.val 0) e.symm).trans (mem_sphere.mp w.2))
    | face => exact h rfl

private theorem cover (k : ℕ) (x : Disk (k + 1)) :
    ∃ n i, x ∈ range (interiorMap (disks k n i)) := by
  rcases lt_or_eq_of_le (mem_closedBall.mp x.2) with h | h
  · exact ⟨_, .face, ⟨x.val, mem_ball.mpr h⟩, rfl⟩
  · exact ⟨_, .vertex ⟨x, mem_sphere.mpr h⟩, center, rfl⟩

private theorem weak (k : ℕ) (F : Set (Disk (k + 1)))
    (h : ∀ n i, IsClosed (F ∩ closure (range (interiorMap (disks k n i))))) : IsClosed F :=
  (isClosed_inter_iff (disks k _ .face) F).mp (h _ .face)

-- The topology is already detected by the single identity disk. The only obstruction is
-- closure finiteness at its boundary, not separation, covering, or the weak topology.
private theorem disk_iff (k : ℕ) : Realized (disks k) ↔ Finite (Rim k) := by
  classical
  constructor
  · intro h; obtain ⟨S, hs⟩ := ((realized_iff _).mp h).boundary _ .face
    let label (x : Rim k) : Label k 0 := .vertex x
    have mem (x : Rim k) : label x ∈ S 0 := by
      obtain ⟨m, hm, j, hj, t, ht⟩ := hs x.val x.2
      cases j with
      | vertex v => obtain rfl : v = x := Subtype.ext ht; exact hj
      | face => exact (lt_irrefl _ hm).elim
    apply Finite.of_injective (fun x ↦ (⟨label x, mem x⟩ : S 0))
    intro x y eq; exact Label.vertex.inj (congrArg Subtype.val eq)
  · intro h
    let : Fintype (Rim k) := Fintype.ofFinite _
    apply (realized_iff _).mpr
    refine ⟨⟨?_, disjointInteriors k, cover k, ?_⟩, weak k⟩
    · intro n i; cases i with
      | vertex v => exact IsEmbedding.of_subsingleton _
      | face => exact IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp IsEmbedding.subtypeVal
    · intro n i; cases i with
      | vertex v =>
        refine ⟨fun _ ↦ ∅, ?_⟩; intro z hz
        have eq : z.val = 0 := Subsingleton.elim _ _
        rw [eq, mem_sphere, dist_self] at hz; exact zero_ne_one hz |>.elim
      | face =>
        let S : ∀ m, Finset (Label k m) := fun m ↦ match m with
          | 0 => Finset.univ.image Label.vertex
          | _ + 1 => ∅
        exact ⟨S, fun z hz ↦ ⟨0, Nat.zero_lt_succ _, .vertex ⟨z, hz⟩,
          Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩, center, rfl⟩⟩

-- In dimension one the same construction really produces the interval's two vertices
-- and single edge; no classical CW instance on the interval is an input.
example : Realized (disks 0) := by
  apply (disk_iff _).mpr
  apply Finite.of_injective (fun z : Rim 0 ↦ decide (0 < z.val.val 0))
  intro x y e; apply Subtype.ext; apply Subtype.ext; funext i
  have side (w : Rim 0) : w.val.val 0 = -1 ∨ w.val.val 0 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp w.2
    simpa [Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs, abs_eq (zero_le_one : (0:ℝ) ≤ 1),
      or_comm] using h
  have i0 : i = 0 := Fin.eq_zero i
  subst i; rcases side x with hx | hx <;> rcases side y with hy | hy <;>
    first | exact hx.trans hy.symm | exfalso; norm_num [hx, hy] at e

-- In dimension two, distinct points along a side of the square give infinitely many vertices.
example : ¬ Realized (disks 1) := by
  intro h; have := (disk_iff _).mp h
  let side (t : unitInterval) : Fin 2 → ℝ := ![1, (t : ℝ)]
  have norm_side (t : unitInterval) : ‖side t‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i; fin_cases i <;> simp [side, Real.norm_eq_abs, abs_of_nonneg t.2.1, t.2.2]
    · simpa [side] using norm_le_pi_norm (side t) 0
  let f (t : unitInterval) : Rim 1 := ⟨⟨side t, mem_closedBall_zero_iff.mpr (norm_side t).le⟩,
    mem_sphere_zero_iff_norm.mpr (norm_side t)⟩
  have inj : Injective f := fun x y e ↦ Subtype.ext (congrArg (fun z : Rim 1 ↦ z.val.val 1) e)
  have : Infinite unitInterval := Set.Icc.infinite (zero_lt_one : (0 : ℝ) < 1)
  have : Finite unitInterval := Finite.of_injective f inj
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite unitInterval)) this

-- A nonregular finite example: identify the two ends of a single one-cell. Only the
-- *interior* disk map is required to embed. The finite criterion supplies weak topology.
private inductive CircleCell : ℕ → Type
  | vertex : CircleCell 0
  | loop : CircleCell 1
private instance instFactPosCirclePeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
private abbrev Circle := AddCircle (2 : ℝ)
private abbrev pole : Circle := ((-1 : ℝ) : Circle)
private def circleMaps : ∀ n, CircleCell n → C(Disk n, Circle)
  | _, .vertex => .const _ pole
  | _, .loop => ⟨fun z ↦ (z.val 0 : Circle),
      (AddCircle.continuous_mk' _).comp ((continuous_apply 0).comp continuous_subtype_val)⟩

private def arc := AddCircle.openPartialHomeomorphCoe (2 : ℝ) (-1)
private theorem norm_oneCoord (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  simp [Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs]
private def coord : Interior 1 ≃ₜ arc.source where
  toFun x := ⟨x.val 0, by
    have h : |x.val 0| < 1 := (norm_oneCoord _).symm ▸ mem_ball_zero_iff.mp x.2
    exact ⟨(abs_lt.mp h).1, by linarith [(abs_lt.mp h).2]⟩⟩
  invFun y := ⟨fun _ ↦ y.val, by
    rw [mem_ball_zero_iff, norm_oneCoord, abs_lt]; exact ⟨y.2.1, by linarith [y.2.2]⟩⟩
  left_inv x := Subtype.ext (funext fun i ↦ congrArg x.val (Fin.eq_zero i).symm)
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply 0).comp continuous_subtype_val
  continuous_invFun := by fun_prop

private def openArc : Interior 1 ≃ₜ ({pole}ᶜ : Set Circle) :=
  coord.trans arc.toHomeomorphSourceTarget
private theorem onArc (x : Interior 1) : interiorMap (circleMaps _ .loop) x = (openArc x).val := rfl
private theorem arcImage : range (interiorMap (circleMaps _ .loop)) = {pole}ᶜ := by
  ext x; constructor
  · rintro ⟨z, rfl⟩; exact (openArc z).2
  · intro hx; exact ⟨openArc.symm ⟨x, hx⟩, congrArg Subtype.val (openArc.apply_symm_apply ⟨x, hx⟩)⟩
private theorem vertexImage : range (interiorMap (circleMaps _ .vertex)) = {pole} := by
  ext x; constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨center, rfl⟩

example : Realized circleMaps := by
  classical
  have : Finite (Σ n, CircleCell n) := Finite.of_injective (fun k ↦ decide (k.fst = 0)) (by
    rintro ⟨_, i⟩ ⟨_, j⟩ h; cases i <;> cases j <;> simp_all)
  apply (realized_iff_of_finite _).mpr; constructor
  · intro n i; cases i with
    | vertex => exact IsEmbedding.of_subsingleton _
    | loop => exact IsEmbedding.subtypeVal.comp openArc.isEmbedding
  · rintro ⟨_, i⟩ _ ⟨_, j⟩ _ h; cases i <;> cases j <;>
      simp_all [Function.onFun, arcImage, vertexImage]
  · intro x; by_cases hx : x = pole
    · exact ⟨_, .vertex, center, hx.symm⟩
    · exact ⟨_, .loop, arcImage.symm ▸ hx⟩
  · intro n i; cases i with
    | vertex =>
      refine ⟨fun _ ↦ ∅, ?_⟩; intro z hz
      rw [Subsingleton.elim z.val 0, mem_sphere, dist_self] at hz; exact (zero_ne_one hz).elim
    | loop =>
      let S : ∀ m, Finset (CircleCell m) := fun m ↦ match m with
        | 0 => {.vertex}
        | _ + 1 => ∅
      refine ⟨S, fun z hz ↦ ⟨0, zero_lt_one, .vertex, Finset.mem_singleton_self _, center, ?_⟩⟩
      have h := mem_sphere_zero_iff_norm.mp hz; rw [norm_oneCoord, abs_eq zero_le_one] at h
      change pole = ((z.val 0 : ℝ) : Circle)
      rcases h with hp | hn
      · rw [hp]
        have e : (((-1 : ℝ) + 2 : ℝ) : Circle) = pole := AddCircle.coe_add_period ..
        exact e.symm.trans (by norm_num)
      · rw [hn]

end MathlibExtTest.CharacteristicRecognition
