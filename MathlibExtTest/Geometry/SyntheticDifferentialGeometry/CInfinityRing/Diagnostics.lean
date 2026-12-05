/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Operations
import all MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Basic
import all MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Manifold
import all MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Free
import all MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.ProductPreserving

/-!
# Trust and signature diagnostics for C∞-rings

The kernel dependencies of the algebra, free-object classifier, manifold function ring,
and categorical equivalence are printed together. Carrier universes remain arbitrary,
and the concrete-category interfaces expose functions without replacing operation
preservation by mere real-algebra preservation. Package-scoped checks examine the
production declarations' documentation, argument use, and simp normal forms.
-/

noncomputable section

open CategoryTheory
open SyntheticDifferentialGeometry SyntheticDifferentialGeometry.CInfinityRing

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Diagnostics

universe u

example : ConcreteCategory.{u} CInfinityRing.{u} (fun R S ↦ Hom R S) := inferInstance
example : Category ProductModel.{u} := inferInstance

#print axioms CInfinityRing.instCommRing
#print axioms CInfinityRing.scalarHom
#print axioms CInfinityRing.Hom.toAlgHom
#print axioms CInfinityRing.freeHomEquiv
#print axioms CInfinityRing.realIsInitial
#print axioms CInfinityRing.freeZeroIsoReal
#print axioms CInfinityRing.smoothFunctions
#print axioms CInfinityRing.smoothFunctionsAlgEquiv
#print axioms CInfinityRing.toFunctor_preservesFiniteProducts
#print axioms CInfinityRing.ofFunctor
#print axioms CInfinityRing.fromNatTrans
#print axioms CInfinityRing.equivalence

#lint- only docBlame unusedArguments simpNF
  in MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Diagnostics
