/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.CRISPRVirusInvasion
import Mathlib.Tactic.NormNum

/-!
# Tests for the CRISPR virus-invasion threshold

The examples in `DomainsTest.Biology.Ecology.CRISPRVirusInvasion` exercise origin instability,
the sensitive-host-only equilibrium, and both strict-threshold cases for constant and
virus-dependent immunity. All stability examples have positive crowding, encounter,
acquisition, death and decay rates, and innate immunity strictly between zero and one.

## References

F. S. Berezovskaya, Y. I. Wolf, E. V. Koonin and G. P. Karev,
"Pseudo-chaotic oscillations in CRISPR-virus coevolution predicted by bifurcation analysis",
Biology Direct 9:13 (2014), Model (1), immunity function (3), and Statement 1,
https://doi.org/10.1186/1745-6150-9-13.
-/

namespace DomainsTest.Biology.Ecology.CRISPRVirusInvasion

open WantedExt.Biology.CRISPRVirusInvasionWanted

example : field 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4) 0 = 0 := by
  exact (equilibrium_classification 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)
    (by norm_num)).1

example : ¬ IsLyapunovStable (field 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)) 0 := by
  exact (equilibrium_classification 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)
    (by norm_num)).2.1

example : ¬ IsLyapunovStable (field 0 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)) 0 := by
  exact (equilibrium_classification 0 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)
    (by norm_num)).2.1

example : field 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4) (0, 1 / 2, 0) = 0 := by
  exact ((equilibrium_classification 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)
    (by norm_num)).2.2 (by norm_num)).1

example : IsAsymptoticallyStable (field 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4))
    (0, 1 / 2, 0) := by
  have h := ((equilibrium_classification 2 3 1 1 2 1 (1 / 4) (fun _ => 3 / 4)
    (by norm_num)).2.2 (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨3 / 4, by norm_num, by norm_num, rfl⟩)
  exact h.1 (by norm_num) (by norm_num)

example : ¬ IsLyapunovStable (field 2 3 1 1 2 2 (1 / 4) (fun _ => 3 / 4))
    (0, 1 / 2, 0) := by
  have h := ((equilibrium_classification 2 3 1 1 2 2 (1 / 4) (fun _ => 3 / 4)
    (by norm_num)).2.2 (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨3 / 4, by norm_num, by norm_num, rfl⟩)
  exact h.2 (by norm_num)

example : IsAsymptoticallyStable
    (field 2 3 1 1 2 1 (1 / 4) (fun z => (1 - 1 / 4) * Real.exp (-2 * z) + 1 / 4))
    (0, 1 / 2, 0) := by
  have h := ((equilibrium_classification 2 3 1 1 2 1 (1 / 4)
    (fun z => (1 - 1 / 4) * Real.exp (-2 * z) + 1 / 4) (by norm_num)).2.2 (by norm_num)).2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨2, by norm_num, rfl⟩)
  exact h.1 (by norm_num) (by norm_num)

example : ¬ IsLyapunovStable
    (field 2 3 1 1 2 2 (1 / 4) (fun z => (1 - 1 / 4) * Real.exp (-2 * z) + 1 / 4))
    (0, 1 / 2, 0) := by
  have h := ((equilibrium_classification 2 3 1 1 2 2 (1 / 4)
    (fun z => (1 - 1 / 4) * Real.exp (-2 * z) + 1 / 4) (by norm_num)).2.2 (by norm_num)).2
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨2, by norm_num, rfl⟩)
  exact h.2 (by norm_num)

end DomainsTest.Biology.Ecology.CRISPRVirusInvasion
