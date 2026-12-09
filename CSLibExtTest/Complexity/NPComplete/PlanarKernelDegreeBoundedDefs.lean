/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBoundedDefs

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : Kernel.KernelInstance) :
    planarKernelDegreeBoundedDec (bitEncode i) = true ↔ WellFormed i ∧ Kernel.KernelFeasible i := by
  simp [planarKernelDegreeBoundedDec, bitDecode_bitEncode]

/-- Arcs of the digraph of an instance are the listed pairs. -/
private theorem kadj (i : Kernel.KernelInstance) (u v : Fin i.1) :
    (Kernel.Graph i).Adj u v ↔ ((u : ℕ), (v : ℕ)) ∈ i.2 := Iff.rfl

/-- Every graph on two vertices is drawn without crossings on a line. -/
private theorem isPlanar_two (G : SimpleGraph (Fin 2)) : G.IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℝ), 0), ?_, ?_, ?_⟩
  · intro a b h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact Fin.ext h
  · intro v w hvw h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact G.ne_of_adj hvw (Fin.ext h)
  · intro v w x y hvw hxy hne
    exfalso
    apply hne
    have h1 := G.ne_of_adj hvw
    have h2 := G.ne_of_adj hxy
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    have := v.isLt; have := w.isLt; have := x.isLt; have := y.isLt
    ext z
    have := z.isLt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    omega

/-- One arc `0 → 1`. -/
private abbrev oneArc : Kernel.KernelInstance := (2, [(0, 1)])

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev triangle : Kernel.KernelInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- `{1}` is a kernel of `oneArc`: no arc inside it, and `0` has an arc into it. -/
private theorem oneArc_feasible : Kernel.KernelFeasible oneArc :=
  ⟨{1}, by simp only [kadj]; decide, by simp only [kadj]; decide⟩

set_option synthInstance.maxSize 1024 in
/-- The directed triangle has no kernel: a kernel contains at most one vertex of the triangle,
since each two vertices are joined by an arc, and that vertex leaves its successor without an
arc into the set. -/
private theorem triangle_infeasible : ¬ Kernel.KernelFeasible triangle := by
  rintro ⟨S, hind, habs⟩
  revert hind habs
  simp only [kadj]
  revert S
  decide

/-- The decision problem accepts the encoding of `oneArc`. -/
example : planarKernelDegreeBoundedDec (bitEncode oneArc) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold Kernel.WellFormed; decide, isPlanar_two _,
    by unfold inDegree outDegree; decide⟩, oneArc_feasible⟩

/-- It rejects the encoding of the directed triangle, which has no kernel. Its arcs and degrees
satisfy the restriction (every vertex has one arc in and one out); its planarity is not checked
here, and rejection follows from infeasibility alone. -/
example : Kernel.WellFormed triangle ∧
    (∀ v, inDegree triangle v + outDegree triangle v ≤ 3 ∧ inDegree triangle v ≤ 2 ∧
      outDegree triangle v ≤ 2) ∧
    planarKernelDegreeBoundedDec (bitEncode triangle) = false :=
  ⟨by unfold Kernel.WellFormed; decide, by unfold inDegree outDegree; decide, by
    simp [planarKernelDegreeBoundedDec, bitDecode_bitEncode, triangle_infeasible]⟩

/-- Malformed: out-degree `3` at vertex `0`. The leaves `{1, 2, 3}` form a kernel, so the
feasibility predicate alone accepts the instance; the degree bound rejects it. -/
example : Kernel.KernelFeasible ((4, [(0, 1), (0, 2), (0, 3)]) : Kernel.KernelInstance) ∧
    planarKernelDegreeBoundedDec
      (bitEncode ((4, [(0, 1), (0, 2), (0, 3)]) : Kernel.KernelInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)]) : Kernel.KernelInstance) :=
    fun h => absurd (h.2.2 0).2.2 (by unfold outDegree; decide)
  exact ⟨⟨{1, 2, 3}, by simp only [kadj]; decide, by simp only [kadj]; decide⟩, by
    simp [planarKernelDegreeBoundedDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop, and a repeated arc. -/
example : ¬ Kernel.WellFormed ((1, [(0, 0)]) : Kernel.KernelInstance) ∧
    ¬ Kernel.WellFormed ((2, [(0, 1), (0, 1)]) : Kernel.KernelInstance) := by
  unfold Kernel.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : planarKernelDegreeBoundedDec [true] = false := by
  have h : bitDecode (α := Kernel.KernelInstance) [true] = none := rfl
  simp [planarKernelDegreeBoundedDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
