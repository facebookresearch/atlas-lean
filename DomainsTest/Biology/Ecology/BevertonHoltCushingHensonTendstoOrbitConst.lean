/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BevertonHoltCushingHensonTendstoOrbitConst
import Mathlib.Tactic.NormNum

/-!
# Tests for autonomous Beverton–Holt convergence

Concrete positive orbits starting below and above carrying capacity converge to that capacity.

## References

* S. Elaydi and R. J. Sacker, "Nonautonomous Beverton–Holt equations and the
  Cushing–Henson conjectures", J. Difference Equ. Appl. 11 (2005) 337–346.
-/

namespace DomainsTest.Biology.Ecology.BevertonHoltCushingHensonTendstoOrbitConst

open Domains.Biology.Ecology.BevertonHoltCushingHenson (orbit)
open WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted (tendsto_orbit_const)
open Filter Topology

example : Tendsto (orbit 2 (fun _ => 3) 1) atTop (𝓝 3) := by
  exact tendsto_orbit_const (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (orbit 2 (fun _ => 3) 5) atTop (𝓝 3) := by
  exact tendsto_orbit_const (by norm_num) (by norm_num) (by norm_num)

end DomainsTest.Biology.Ecology.BevertonHoltCushingHensonTendstoOrbitConst
