/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Chemistry.DirectExchangesActivityVector
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace WantedExt.Chemistry.OneAssemblyFactoryGateWanted

open scoped Matrix

/-- **One assembly at the factory gate.** A supplier produces `q > 0` components per batch;
an assembly line consumes `k ≥ 0` components and delivers `y > 0` acceptable assemblies per
batch. Let `u` and `v` be their separate, direct inventory vectors per batch, sharing `e`
elementary-flow rows. With `A = !![q, -k; 0, y]`, `f = ![0, 1]`, `B` the `e × 2` matrix with
columns `u` and `v`, and activity vector `x = A⁻¹ *ᵥ f`, this is the exact instance of
`MathlibExt.Chemistry.directExchanges_activityVector` at `n = 2`: the determinant is
`q * y > 0` (a unit), `A *ᵥ x = f`, the activity levels are `x 0 = k / (q * y)` and
`x 1 = 1 / y`, the component row nets to zero (no purchase, export, loss or accumulation)
while the assembly row nets to one delivered assembly, and the inventory per delivered
assembly is `G = B *ᵥ x = (k / (q * y)) • u + (1 / y) • v`, pointwise
`G i = (k / (q * y)) * u i + (1 / y) * v i`. The two process groups partition all included
activities from extraction to the gate (cradle-to-gate); the only intergroup product is the
component, there are no co-products, the supplier makes no assemblies (`A 1 0 = 0`) and the
line makes no components, the downstream function is unspecified, the unit of analysis is one
intermediate assembly at the gate (the reference flow `f`), and use and disposal are outside
the inventory.

All quantities are real scalars and the elementary-flow rows are finitely many, as in the
cited fixed-coefficient model.

Sources: WRI and WBCSD, *Product Life Cycle Accounting and Reporting Standard* (2011),
§6.3.3, “Defining the unit of analysis for intermediate products”,
https://ghgprotocol.org/sites/default/files/standards/Product-Life-Cycle-Accounting-Reporting-Standard_041613.pdf;
T. Schaubroeck, *A more basic modeling framework for life cycle methods to cover non-linear,
dynamic, and integrated effects–looking beyond linear inverse modeling* (2022), Introduction,
equation (1), https://doi.org/10.3389/frsus.2022.957017;
*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”, “Terminology”
and “Step 2: Life Cycle Inventory”,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/. -/
public theorem_wanted oneAssembly_factoryGate (q k y : ℝ) (e : ℕ) (u v : Fin e → ℝ)
    (hq : 0 < q) (hk : 0 ≤ k) (hy : 0 < y) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![q, -k; 0, y]
    let f : Fin 2 → ℝ := ![0, 1]
    let B : Matrix (Fin e) (Fin 2) ℝ := fun i j => ![u i, v i] j
    let x : Fin 2 → ℝ := A⁻¹ *ᵥ f
    0 < q * y ∧
    A.det = q * y ∧
    IsUnit A.det ∧
    A *ᵥ x = f ∧
    x 0 = k / (q * y) ∧
    x 1 = 1 / y ∧
    q * x 0 - k * x 1 = 0 ∧
    y * x 1 = 1 ∧
    q * x 0 = k * x 1 ∧
    B *ᵥ x = (k / (q * y)) • u + (1 / y) • v ∧
    (∀ i : Fin e, (B *ᵥ x) i = (k / (q * y)) * u i + (1 / y) * v i)

end WantedExt.Chemistry.OneAssemblyFactoryGateWanted
