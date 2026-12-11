/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.CategoryTheory.Tensor.SemisimpleModuleCategory

/-! # Indecomposability of the regular module category -/

namespace WantedExt.Physics

open CategoryTheory MetaMathlibExt

/-- **The regular module category is indecomposable.** A fusion category `C` over an
algebraically closed field `F`, acting on itself by the tensor product, is nonzero and is not
equivalent by an additive `F`-linear module functor to a product of two nonzero finite
semisimple `C`-module categories. The hypothesis `_hF` retains the page's algebraically
closed setting; the statement's types and predicate do not require it.

Source: V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, §2.3,
example (i) and Definition 7, <https://doi.org/10.1007/s00031-003-0515-6>, for the regular action
and the direct-sum criterion. The source does not prove the regular indecomposability claim
stated here. -/
public theorem_wanted regularModuleCategory_indecomposable (F : Type*) [Field F]
    [_hF : IsAlgClosed F] (C : Type*) [Category* C] [Fusion F C] :
    FusionModule.IsIndecomposable F C C

end WantedExt.Physics
