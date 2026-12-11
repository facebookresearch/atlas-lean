/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfreducible.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.CfContractMap
public import MathlibExt.Combinatorics.FourColor.MinimalCounterexample

/-!
# Reducible configurations

A configuration is reducible when its contract is C-reducible for its ring, and a range of a
configuration list is reducible when each of its configurations is.

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfreducible.v`).

## Main definitions

* `MetaMathlibExt.FourColor.cfreducible`: `CReducible (cfring cf) (cfcontract cf)`.
* `MetaMathlibExt.FourColor.reducibleInRange`: every configuration of a list with index in
  `[j₁, j₂)` is reducible (Gonthier's `reducible_in_range`; indices past the end of the list
  impose nothing).

## Main results

* `MetaMathlibExt.FourColor.reducibleInRange_trans`, `reducibleInRange_single`,
  `reducibleInRange_mono`: reducible ranges are joined, built and restricted.
* `MetaMathlibExt.FourColor.forall_cfreducible_of_reducibleInRange`: a reducible full range
  makes every configuration of the list reducible.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Reducible configurations** (Gonthier's `cfreducible`): the contract `cfcontract cf` is
C-reducible for the ring `cfring cf` of the configuration map `cfmap cf`. -/
def cfreducible (cf : Config) : Prop := Hypermap.CReducible (cfring cf) (cfcontract cf)

/-- **Reducible ranges** (Gonthier's `reducible_in_range`): every configuration `cfs[j]` with
`j₁ ≤ j < j₂` is reducible. -/
def reducibleInRange (j₁ j₂ : ℕ) (cfs : List Config) : Prop :=
  ∀ j, j₁ ≤ j → j < j₂ → ∀ cf, cfs[j]? = some cf → cfreducible cf

/-- **Joining reducible ranges** (Gonthier's `cat_reducible_range`). -/
theorem reducibleInRange_trans {i j k : ℕ} {cfs : List Config} (h₁ : reducibleInRange i j cfs)
    (h₂ : reducibleInRange j k cfs) : reducibleInRange i k cfs := by
  intro m him hmk cf hcf
  by_cases hmj : m < j
  · exact h₁ m him hmj cf hcf
  · exact h₂ m (by omega) hmk cf hcf

/-- **Empty ranges are reducible.** -/
theorem reducibleInRange_self (i : ℕ) (cfs : List Config) : reducibleInRange i i cfs :=
  fun _ h₁ h₂ => absurd (lt_of_le_of_lt h₁ h₂) (lt_irrefl _)

/-- **One reducible configuration** gives a range of length one. -/
theorem reducibleInRange_single {i : ℕ} {cfs : List Config} {cf : Config}
    (hi : cfs[i]? = some cf) (h : cfreducible cf) : reducibleInRange i (i + 1) cfs := by
  intro m h₁ h₂ cf' hcf'
  obtain rfl : m = i := by omega
  rw [hi] at hcf'
  cases hcf'
  exact h

/-- **Reducible lists**: if every configuration of `cfs` is reducible, the whole range is. -/
theorem reducibleInRange_of_forall {cfs : List Config} (h : ∀ cf ∈ cfs, cfreducible cf)
    (i j : ℕ) : reducibleInRange i j cfs := by
  intro m _ _ cf hcf
  exact h cf (List.mem_of_getElem? hcf)

/-- **Monotonicity of reducible ranges**: a reducible range is reducible on every subrange. -/
theorem reducibleInRange_mono {i j i' j' : ℕ} {cfs : List Config} (h : reducibleInRange i j cfs)
    (hi : i ≤ i') (hj : j' ≤ j) : reducibleInRange i' j' cfs :=
  fun m h₁ h₂ cf hcf => h m (by omega) (by omega) cf hcf

/-- **Reducible lists** (the converse of `reducibleInRange_of_forall`): if the whole range of
`cfs` is reducible, every configuration of `cfs` is reducible. -/
theorem forall_cfreducible_of_reducibleInRange {cfs : List Config}
    (h : reducibleInRange 0 cfs.length cfs) : ∀ cf ∈ cfs, cfreducible cf := by
  intro cf hcf
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hcf
  exact h m (Nat.zero_le _) hm _ (List.getElem?_eq_getElem hm)

end MetaMathlibExt.FourColor
