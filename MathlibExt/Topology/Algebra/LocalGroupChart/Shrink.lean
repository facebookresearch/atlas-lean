/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Laws
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
# Shrinking a one-sided chart to a two-sided chart
-/

public noncomputable section
open Set Filter Topology
namespace Topology.LocalGroupChart

variable {G H : Type*} [TopologicalSpace G] [TopologicalSpace H] [MulOneClass G]
  [ContinuousMul G] [LeftCancelMonoid H] {U : Set G} {V : Set H}

/-- **A one-sided product chart restricts to a local group isomorphism.**
Suppose a homeomorphism between identity neighborhoods respects products whenever the factors
and their product are in its source. Inside any prescribed identity neighborhood in the source
space there is an open identity neighborhood on which the restricted homeomorphism and its
inverse both respect products, and its image is open as well. The original neighborhoods need
not be open.

Source: The restriction for topological groups is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.20x, printed
p. 154 (definition p. 153). The prescribed source neighborhood and weaker algebraic and continuity
assumptions are derived here. -/
theorem shrink (hu : U ∈ 𝓝 1) (hv : V ∈ 𝓝 1) (e : U ≃ₜ V)
    (law : preserves (· * ·) (· * ·) e) {D : Set G} (hd : D ∈ 𝓝 1) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ W ⊆ D ∧ ∃ sub : W ⊆ U, ∃ Z ∈ 𝓝 (1 : H), IsOpen Z ∧ Z ⊆ V ∧
      ∃ f : W ≃ₜ Z, (∀ w : W, (f w).val = (e (inclusion sub w)).val) ∧
        preserves (· * ·) (· * ·) f ∧ preserves (· * ·) (· * ·) f.symm := by
  let u : U := ⟨1, mem_of_mem_nhds hu⟩
  have one : (e u).val = 1 := mul_eq_left.mp (law u u u (one_mul _))
  have op : IsOpen ((fun v : U => (e v).val) ⁻¹' interior V) :=
    isOpen_interior.preimage (continuous_subtype_val.comp e.continuous)
  obtain ⟨O, oO, hO⟩ := isOpen_induced_iff.mp op
  have idO : (1 : G) ∈ O := by
    change u ∈ (Subtype.val : U → G) ⁻¹' O; rw [hO]; change (e u).val ∈ interior V
    rw [one]; exact mem_interior_iff_mem_nhds.mpr hv
  obtain ⟨W, ow, h1, prod⟩ :=
    exists_open_nhds_one_split (inter_mem (inter_mem hu hd) (oO.mem_nhds idO))
  have mul (x : G) (hx : x ∈ W) (y : G) (hy : y ∈ W) := (prod x hx y hy).1
  have inc (w : G) (h : w ∈ W) : w ∈ U ∩ D := by simpa using mul w h 1 h1
  let sub : W ⊆ U := fun _ h => (inc _ h).1
  let F (w : W) := (e (inclusion sub w)).val
  have emb : IsEmbedding F := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (.inclusion sub))
  have openZ : IsOpen (range F) := by
    obtain ⟨P, oP, hP⟩ := isOpen_induced_iff.mp (ow.preimage
      (continuous_subtype_val.comp e.symm.continuous))
    have ex : range F = P ∩ interior V := by
      ext y; constructor
      · rintro ⟨w, rfl⟩
        have v : inclusion sub w ∈ (Subtype.val : U → G) ⁻¹' O := by
          simpa using (prod w w.property 1 h1).2
        rw [hO] at v; refine ⟨?_, v⟩
        change e (inclusion sub w) ∈ (Subtype.val : V → H) ⁻¹' P
        rw [hP]; simp
      · rintro ⟨yp, yv⟩; let z : V := ⟨y, interior_subset yv⟩
        have mem : z ∈ (Subtype.val : V → H) ⁻¹' P := yp
        rw [hP] at mem; refine ⟨⟨(e.symm z).val, mem⟩, ?_⟩
        change (e (e.symm z)).val = z.val; simp
    rw [ex]; exact oP.inter isOpen_interior
  have near : range F ∈ 𝓝 (1 : H) := by
    exact openZ.mem_nhds ⟨⟨1, h1⟩, one⟩
  refine ⟨W, ow, h1, fun w hw => (inc w hw).2, sub, range F, near, openZ, ?_, emb.toHomeomorph,
    fun _ => rfl, ?_, (inverse_iff ..).mpr ?_⟩
  · rintro _ ⟨w, rfl⟩; exact (e (inclusion sub w)).property
  · intro x y z eq; exact law (inclusion sub x) (inclusion sub y) (inclusion sub z) eq
  · intro x y z eq
    let p : U := ⟨x.val * y.val, (mul _ x.property _ y.property).1⟩
    have h := law (inclusion sub x) (inclusion sub y) p rfl
    exact congrArg Subtype.val (e.injective (Subtype.ext (h.symm.trans eq)))

end Topology.LocalGroupChart
