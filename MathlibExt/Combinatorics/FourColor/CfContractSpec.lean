/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcontract.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.CfContractValid

/-!
# Configuration contracts: the contracted program

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfcontract.v`).

When the contracted program `contractProg cf` of a configuration exists, the contract
`cfcontract cf` is valid for the configuration ring, the contracted program has a ring of the
same size, and every contract ring trace of the configuration is a ring trace of the map of the
contracted program. This is how the reducibility check consumes contracts.

## Main results

* `MetaMathlibExt.FourColor.contractProg_spec`: the specification of `contractProg`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **The specification of the contracted program** (from Gonthier's `cfctr_correct` and
`cfcontract_valid`): the contract of the configuration is valid, the contracted program has a
ring of the same size, and contract ring traces of the configuration ring are ring traces of the
contracted map. -/
theorem contractProg_spec {cf : Config} {cpc : Cprog} (h : contractProg cf = some cpc) :
    Hypermap.ValidContract (cfring cf) (cfcontract cf) ∧ cprsize cpc = cprsize cf.prog ∧
      ∀ et, Hypermap.CcRingTrace (cfcontract cf) (cfring cf).reverse et →
        Hypermap.RingTrace ((cpmap cpc).map.cpring (cpmap cpc).pt) et := by
  have hv := validContract_of_contractProg h
  have hc : cfctr (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) cf.prog =
      some cpc := by
    rcases hcf : cfctr (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) cf.prog
      with _ | cpc'
    · simp [contractProg, hcf] at h
    · simp only [contractProg, hcf] at h
      split_ifs at h
      exact h
  have hlr : (List.replicate (cprsize cf.prog) false).length = cprsize cf.prog :=
    List.length_replicate
  refine ⟨hv, ?_, ?_⟩
  · rw [cprsize_cfctr _ _ _ _ hc hlr, List.count_replicate_self]
  · rintro et ⟨k, hk, rfl⟩
    have hlen : (cpRing cf.prog).length = cprsize cf.prog := Hypermap.size_ring_cpmap cf.prog
    have hk' : (cpmap cf.prog).map.CcColoring
        (bmask (List.replicate (cprsize cf.prog) false) (cpRing cf.prog) ++
          bmask (cfcontractMask cf) (ctrenum cf.prog)) k := by
      rw [bmask_replicate_false, List.nil_append]
      exact hk
    obtain ⟨k', hk'c, hk'r⟩ := cfctr_correct cf.prog _ _ cpc hc hlr
      (length_ctrmask _ _) k hk'
    refine ⟨k', hk'c, ?_⟩
    change trace ((cpRing cf.prog).reverse.reverse.map k) = trace ((cpRing cpc).map k')
    rw [List.reverse_reverse, hk'r, List.map_replicate, Bool.not_false, ← hlen,
      bmask_replicate_true]
    rfl

end MetaMathlibExt.FourColor
