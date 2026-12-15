/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.ThermalFermionCylinder

/-! Diagnostics for the specified thermal cylinder map and fermion kernel. -/

#check ConformalFieldTheory.ThermalFermion.cylinderCoordinate
#check ConformalFieldTheory.ThermalFermion.halfJacobian
#check ConformalFieldTheory.ThermalFermion.thermalContraction

#print axioms ConformalFieldTheory.ThermalFermion.hasDerivAt_cylinderCoordinate
#print axioms ConformalFieldTheory.ThermalFermion.deriv_cylinderCoordinate
#print axioms ConformalFieldTheory.ThermalFermion.halfJacobian_sq
#print axioms ConformalFieldTheory.ThermalFermion.cylinderCoordinate_periodic
#print axioms ConformalFieldTheory.ThermalFermion.halfJacobian_antiperiodic
#print axioms ConformalFieldTheory.ThermalFermion.thermalContraction_antiperiodic
#print axioms ConformalFieldTheory.ThermalFermion.thermalContraction_eq_sinh
