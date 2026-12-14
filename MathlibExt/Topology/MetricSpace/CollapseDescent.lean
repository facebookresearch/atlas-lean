/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.MetricSpace.CollapseDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! # Lipschitz descent and quotient topology for a one-set collapse -/
noncomputable section
open Metric TopologicalSpace Set Function Topology
open scoped NNReal
namespace MetricCollapse
variable {X Y : Type*} [MetricSpace X] (A : Closeds X)

public def descend (f : X → Y) (v : Y) : Space A → Y
  | .vertex => v
  | .exterior x _ => f x

public theorem descend_vertex (f : X → Y) (v : Y) : descend A f v .vertex = v := by rfl

public theorem descend_exterior (f : X → Y) (v : Y) (x : X) (hx : x ∉ A) :
    descend A f v (.exterior x hx) = f x := by rfl

public theorem descend_project (f : X → Y) (v : Y) (hv : ∀ x ∈ A, f x = v) (x : X) :
    descend A f v (project A x) = f x := by
  by_cases hx : x ∈ A
  · rw [project_mem A hx, descend_vertex, hv x hx]
  · rw [project_notMem A hx]; rfl

variable [Nonempty A]

private lemma bound [PseudoMetricSpace Y] {g : Space A → Y} {K : ℝ≥0}
    (h : LipschitzWith K (g ∘ project A)) (x : X) :
    dist (g (project A x)) (g .vertex) ≤ K * infDist x A := by
  have sep (a : X) (ha : a ∈ A) : dist (g (project A x)) (g .vertex) ≤ K * dist x a := by
    simpa only [comp_apply, project_mem A ha] using h.dist_le_mul x a
  rcases K.coe_nonneg.eq_or_lt with hk | hk
  · obtain ⟨a⟩ := (inferInstance : Nonempty A)
    simpa only [← hk, zero_mul] using sep a a.property
  · rw [mul_comm, ← div_le_iff₀ hk, le_infDist (nonempty_coe_sort.mp inferInstance)]
    intro a ha; rw [div_le_iff₀ hk, mul_comm]; exact sep a ha

public theorem lipschitz_iff [PseudoMetricSpace Y] (g : Space A → Y) (K : ℝ≥0) :
    LipschitzWith K g ↔ LipschitzWith K (g ∘ project A) := by
  constructor
  · intro h; simpa using h.comp (project_lipschitz A)
  · intro h; apply LipschitzWith.of_dist_le_mul; intro p q
    obtain ⟨x, rfl⟩ := project_surjective A p; obtain ⟨y, rfl⟩ := project_surjective A q
    rw [dist_project, mul_min_of_nonneg _ _ K.coe_nonneg]; apply le_min (h.dist_le_mul x y)
    rw [mul_add]
    exact (dist_triangle_right _ _ (g .vertex)).trans (add_le_add (bound A h x) (bound A h y))

/-- **Lipschitz maps descend through a metric collapse with the same bound.**
A Lipschitz map into a pseudometric space that is constant on the nonempty closed set
factors uniquely through its metric collapse with the original Lipschitz bound.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem existsUnique_descent [PseudoMetricSpace Y] {K : ℝ≥0} (f : X → Y)
    (h : LipschitzWith K f) (v : Y) (hv : ∀ x ∈ A, f x = v) :
    ∃! g : Space A → Y, LipschitzWith K g ∧ ∀ x, g (project A x) = f x := by
  have eq := descend_project A f v hv
  refine ⟨descend A f v, ⟨(lipschitz_iff ..).mpr ?_, eq⟩, ?_⟩
  · rw [show descend A f v ∘ project A = f from funext eq]; exact h
  · intro g hg; funext p; obtain ⟨x, rfl⟩ := project_surjective A p
    exact (hg.2 x).trans (eq x).symm

/-- **When the collapse metric induces the quotient topology.**
For a nonempty closed subset of a metric space, the metric collapse projection is a
quotient map exactly when every open neighborhood of the entire subset contains some
positive-radius metric thickening of that subset.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem quotient_iff_tubes : IsQuotientMap (project A) ↔
    ∀ U : Set X, IsOpen U → (A : Set X) ⊆ U → ∃ r > 0, {x | infDist x A < r} ⊆ U := by
  constructor
  · intro q U op sub
    have eq : project A ⁻¹' (project A '' U) = U := by
      ext x; constructor
      · rintro ⟨y, hy, h⟩; rcases (project_eq A y x).mp h with rfl | h
        · exact hy
        · exact sub h.2
      · exact mem_image_of_mem _
    have o : IsOpen (project A '' U) := q.isOpen_preimage.mp (by rwa [eq])
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    obtain ⟨r, hr, inc⟩ := Metric.isOpen_iff.mp o .vertex
      ⟨a, sub a.property, project_mem A a.property⟩
    refine ⟨r, hr, fun x hx ↦ ?_⟩
    rw [← eq]; exact inc (show dist (project A x) .vertex < r by rwa [dist_vertex])
  · intro tube; refine ⟨.of_isOpen_preimage_iff_isOpen (fun U ↦ ⟨?_, fun h ↦
        h.preimage (project_lipschitz A).continuous⟩), project_surjective A⟩
    intro op; apply Metric.isOpen_iff.mpr; intro p hp
    cases p with
    | vertex =>
      obtain ⟨r, hr, sub⟩ := tube _ op (fun x hx ↦ by
        change project A x ∈ U; rwa [project_mem A hx])
      refine ⟨r, hr, fun q hq ↦ ?_⟩; obtain ⟨y, rfl⟩ := project_surjective A q
      apply sub; change infDist y A < r; simpa only [mem_ball, dist_vertex] using hq
    | exterior x hx =>
      rw [← project_notMem A hx] at hp ⊢
      obtain ⟨r, hr, inc⟩ := Metric.isOpen_iff.mp op x hp
      have d := (A.isClosed.notMem_iff_infDist_pos (nonempty_coe_sort.mp inferInstance)).mp hx
      refine ⟨min r (infDist x A), lt_min hr d, fun q hq ↦ ?_⟩
      obtain ⟨y, rfl⟩ := project_surjective A q
      rw [mem_ball, dist_project] at hq
      rcases min_lt_iff.mp hq with direct | shortcut
      · exact inc (direct.trans_le (min_le_left ..))
      · exact (not_lt_of_ge (le_add_of_nonneg_left infDist_nonneg)
          (shortcut.trans_le (min_le_right ..))).elim

public theorem quotient_of_compact (hc : IsCompact (A : Set X)) : IsQuotientMap (project A) := by
  apply (quotient_iff_tubes A).mpr; intro U op hU
  obtain ⟨r, hr, inc⟩ := hc.exists_thickening_subset_open op hU
  exact ⟨r, hr, fun _ hx ↦ inc
    ((mem_thickening_iff_infDist_lt (nonempty_coe_sort.mp inferInstance)).mpr hx)⟩

end MetricCollapse
end
