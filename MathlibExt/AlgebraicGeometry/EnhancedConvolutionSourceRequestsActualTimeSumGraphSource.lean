/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BorderedRealTimeModels

/-!
# Properness of the finite time-sum graph projection

For a Hausdorff base `M`, the closure of the finite real addition graph over `M` stays on the
locus where the source and target base coordinates agree. Dropping the duplicate base coordinate
identifies the graph closure with a closed subset of `(M × (EReal × EReal)) × EReal`. Its source
projection is proper because the last factor is compact. No extension of addition to opposite
infinities is needed.

## References

* Andrea D’Agnolo and Masaki Kashiwara, *Riemann-Hilbert correspondence for holonomic D-modules*,
  Publ. Math. Inst. Hautes Études Sci. **123** (2016), 69–197.
  Definition 3.2.1 gives the graph-properness criterion; the time sum is the map `μ` in (4.1.1)
  following Notation 4.1.1, used in Definition 4.1.2.
  https://doi.org/10.1007/s10240-015-0076-y
-/

set_option autoImplicit false
public section

namespace WantedExt.AlgebraicGeometry.EnhancedConvolutionSourceRequests

open Set
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels
open MathlibExt.AlgebraicGeometry.BorderedRealTimeModels

/-- Graph properness of the computed finite real sum over the actual Hausdorff base. -/
theorem actual_time_sum_graph_source (M : TopCat.{0}) [T2Space M] : TimeSumGraphSource M := by
  constructor
  let B := M × (EReal × EReal)
  let G : Set (B × (M × EReal)) := graphClosure (doubleTimeSpace M) (enhancedSpace M)
    (timeSumInterior M)
  let insert : B × EReal → B × (M × EReal) := fun p ↦ (p.1, (p.1.1, p.2))
  have hInsert : Continuous insert :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hClosed : IsClosed G := isClosed_closure
  have hDiagClosed : IsClosed {p : B × (M × EReal) | p.1.1 = p.2.1} :=
    isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  have hDiag : G ⊆ {p : B × (M × EReal) | p.1.1 = p.2.1} := by
    refine closure_minimal ?_ hDiagClosed
    rintro _ ⟨x, rfl⟩
    rfl
  have hInsertDrop (p : G) : insert (p.val.1, p.val.2.2) = p.val :=
    Prod.ext rfl (Prod.ext (hDiag p.property) rfl)
  have hMem (p : G) : (p.val.1, p.val.2.2) ∈ insert ⁻¹' G := by
    simpa only [mem_preimage, hInsertDrop p] using p.property
  let e : G ≃ₜ (insert ⁻¹' G) :=
    { toFun := fun p ↦ ⟨(p.val.1, p.val.2.2), hMem p⟩
      invFun := fun p ↦ ⟨insert p.val, p.property⟩
      left_inv := fun p ↦ Subtype.ext (hInsertDrop p)
      right_inv := fun p ↦ Subtype.ext rfl
      continuous_toFun := ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp
        continuous_subtype_val).subtype_mk hMem
      continuous_invFun := (hInsert.comp continuous_subtype_val).subtype_mk (fun p ↦ p.property) }
  exact (isProperMap_fst_of_compactSpace.restrict (hClosed.preimage hInsert)).comp e.isProperMap

end WantedExt.AlgebraicGeometry.EnhancedConvolutionSourceRequests
