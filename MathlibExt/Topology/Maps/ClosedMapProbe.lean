/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic

/-! # Detecting closed maps with countably compact fibers by one sequence -/

public section

open Filter Set Topology OnePoint
open scoped OnePoint

namespace ClosedMapProbe

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- **Closed maps with countably compact fibers stay closed with a first-countable factor.**
If $f$ is closed and every fiber of $f$ is countably compact, then its product with the identity
of any first-countable space is closed. Neither continuity nor surjectivity of $f$ is assumed.

Source: The compact-factor projection result is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.19, p. 109, after the projection question in 20.18. This is context only;
the result for countably compact fibers is derived here. -/
theorem product_closed (hf : IsClosedMap f) (hc : ∀ y, IsCountablyCompact (f ⁻¹' {y}))
    (Z : Type*) [TopologicalSpace Z] [FirstCountableTopology Z] :
    IsClosedMap (Prod.map f (id : Z → Z)) := by
  rw [isClosedMap_iff_kernImage]
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨y, z⟩ hp
  obtain ⟨B, hb⟩ := (𝓝 z).exists_antitone_basis
  -- Shrinking the parameter neighborhood gives an increasing open cover of the fiber.
  let U (n : ℕ) := interior {a : X | ∀ w ∈ B n, (a, w) ∈ S}
  have mono : Monotone U := fun _ _ h ↦ interior_mono fun _ ha w hw ↦ ha w (hb.antitone h hw)
  have cover : f ⁻¹' {y} ⊆ ⋃ n, U n := by
    intro x hx
    have hs : (x, z) ∈ S := hp (show Prod.map f id (x, z) = (y, z) from Prod.ext hx rfl)
    obtain ⟨A, hA, V, hV, sub⟩ := mem_nhds_prod_iff.mp (hS.mem_nhds hs)
    obtain ⟨n, _, hn⟩ := hb.toHasBasis.mem_iff.mp hV
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr (mem_of_superset hA
      fun a ha w hw ↦ sub (show (a, w) ∈ A ×ˢ V from ⟨ha, hn hw⟩))⟩
  obtain ⟨n, hn⟩ := (hc y).elim_directed_cover U (fun _ ↦ isOpen_interior) cover mono.directed_le
  have hu : kernImage f (U n) ∈ 𝓝 y := (isClosedMap_iff_kernImage.mp hf isOpen_interior).mem_nhds
    (fun _ h ↦ hn h)
  refine mem_of_superset (prod_mem_nhds hu (hb.mem n)) ?_
  rintro ⟨b, w⟩ ⟨hbu, hw⟩ ⟨a, v⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp e
  change v = w at e₂
  exact interior_subset (hbu e₁) v (e₂.symm ▸ hw)

private lemma forget_parameter {Z : Type*} [TopologicalSpace Z] (z : Z)
    (h : IsClosedMap (Prod.map f (id : Z → Z))) : IsClosedMap f := by
  intro C hC
  have closed := (h _ (hC.prod (isClosed_univ : IsClosed (univ : Set Z)))).preimage
    (continuous_id.prodMk (continuous_const (y := z)))
  rw [prodMap_image_prod, image_id] at closed
  convert closed using 1
  ext b; simp

private lemma at_infinity : comap ((↑) : ℕ → OnePoint ℕ) (𝓝 ∞) = atTop := by
  rw [comap_coe_nhds_infty, coclosedCompact_eq_cocompact, cocompact_eq_cofinite,
    Nat.cofinite_eq_atTop]

private lemma fiber_countablyCompact (h : IsClosedMap (Prod.map f (id : OnePoint ℕ → OnePoint ℕ)))
    (y : Y) : IsCountablyCompact (f ⁻¹' {y}) := by
  apply IsCountablyCompact.of_seq_clusterPt
  intro u hu
  -- The finite tags record the sequence; its closure at infinity records cluster points.
  let G : ℕ → X × OnePoint ℕ := fun n ↦ (u n, n)
  let M := Prod.map f (id : OnePoint ℕ → OnePoint ℕ)
  have conv : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := at_infinity ▸ tendsto_comap
  have lim : (y, ∞) ∈ M '' closure (range G) := by
    apply (h _ isClosed_closure).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds conv)
    filter_upwards [hu] with n hn
    exact ⟨G n, subset_closure (mem_range_self n), Prod.ext hn rfl⟩
  obtain ⟨⟨x, z⟩, hx, eq⟩ := lim
  obtain ⟨hxy, hz⟩ := Prod.ext_iff.mp eq
  change z = ∞ at hz
  subst z
  refine ⟨x, hxy, mapClusterPt_iff_frequently.mpr fun V hV ↦ ?_⟩
  rw [frequently_atTop]
  intro N
  have tailMem : Ici N ∈ comap ((↑) : ℕ → OnePoint ℕ) (𝓝 ∞) :=
    at_infinity ▸ Ici_mem_atTop N
  obtain ⟨W, hW, ht⟩ := mem_comap.mp tailMem
  obtain ⟨_, hn, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp hx _ (prod_mem_nhds hV hW)
  exact ⟨n, ht hn.2, hn.1⟩

/-- **A single convergent sequence detects closedness with countably compact fibers.**
A map $f:X\to Y$ is closed and each of its fibers is countably compact if and only if the
product of $f$ with the identity of the one-point compactification of discrete $\mathbb N$
is closed. The spaces need not be Hausdorff, and $f$ need not be continuous or surjective.

Source: The compact-factor projection result is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.19, p. 109, after the projection question in 20.18. This is context only;
the fixed convergent-sequence criterion is derived here. -/
theorem onePoint_nat_iff : IsClosedMap (Prod.map f (id : OnePoint ℕ → OnePoint ℕ)) ↔
    IsClosedMap f ∧ ∀ y, IsCountablyCompact (f ⁻¹' {y}) := by
  let : FirstCountableTopology (OnePoint ℕ) := ⟨OnePoint.rec (by
    rw [nhds_infty_eq, coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    infer_instance) (fun n ↦ by rw [nhds_coe_eq]; infer_instance)⟩
  exact ⟨fun h ↦ ⟨forget_parameter ∞ h, fiber_countablyCompact h⟩,
    fun ⟨h, hc⟩ ↦ product_closed h hc _⟩

/-- **Closed projection over the convergent sequence characterizes countable compactness.**
A space $X$ is countably compact if and only if the projection from its product with the
one-point compactification of discrete $\mathbb N$ onto that compactification is closed.

Source: The compact-factor projection result is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.19, p. 109, after the projection question in 20.18. This is context only;
the countable-compactness equivalence is derived here. -/
theorem projection_iff (X : Type*) [TopologicalSpace X] :
    IsClosedMap (Prod.snd : X × OnePoint ℕ → OnePoint ℕ) ↔ CountablyCompactSpace X := by
  let f : X → Unit := fun _ ↦ ()
  let e : Unit × OnePoint ℕ ≃ₜ OnePoint ℕ := Homeomorph.punitProd _
  constructor
  · intro h
    have h' : IsClosedMap (Prod.map f (id : OnePoint ℕ → OnePoint ℕ)) := e.symm.isClosedMap.comp h
    have hc := (onePoint_nat_iff.mp h').2 PUnit.unit
    exact isCountablyCompact_univ_iff.mp (by simpa [f] using hc)
  · intro h
    have hc : ∀ y, IsCountablyCompact (f ⁻¹' {y}) := fun y ↦ by
      simpa [f] using h.isCountablyCompact_univ
    exact e.isClosedMap.comp (onePoint_nat_iff.mpr ⟨isClosedMap_const, hc⟩)

end ClosedMapProbe
