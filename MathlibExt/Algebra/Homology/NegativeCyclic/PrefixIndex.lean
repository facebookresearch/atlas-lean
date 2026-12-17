/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Data.Int.Basic
public meta import Mathlib.Tactic

/-!
# Natural stages of the integer product-prefix tower

The inclusion $\mathbb N^{\mathrm{op}}\to\mathbb Z^{\mathrm{op}}$ is left
adjoint to the nonnegative-part map $z\mapsto\max(z,0)$, valued in
$\mathbb N^{\mathrm{op}}$. Its unit is the identity, and its counit is the
inequality $z\le\max(z,0)$ in the underlying integer order.

Consequently this inclusion is initial and preserves the limit when a
prefix tower indexed by reversed integers is restricted to natural stages.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CochainComplex.NegativeCyclic

/-- **Natural stages as reversed integer stages.**

Regard $\mathbb N^{\mathrm{op}}$ and $\mathbb Z^{\mathrm{od}}$ as order categories. Let
$\nu(N)=N\in\mathbb Z$ and let $\rho(z)=\max(z,0)\in\mathbb N$. Their maps are the unique
reversed-order morphisms with these endpoints.

The functor is $\nu:\mathbb N^{\mathrm{op}}\to\mathbb Z^{\mathrm{od}}$, with $\nu(N)=N$ and the
original reversed-order maps.

Source: derived here. -/
def negativePrefixIndex : ℕᵒᵖ ⥤ OrderDual ℤ where
  obj n := Int.ofNat n.unop
  map {n m} f := homOfLE (show Int.ofNat m.unop ≤ Int.ofNat n.unop from by
    have h : m.unop ≤ n.unop := leOfHom f.unop
    omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Nonnegative-part retraction of the prefix index.**

Regard $\mathbb N^{\mathrm{op}}$ and $\mathbb Z^{\mathrm{od}}$ as order categories. Let
$\nu(N)=N\in\mathbb Z$ and let $\rho(z)=\max(z,0)\in\mathbb N$. Their maps are the unique
reversed-order morphisms with these endpoints.

The retraction is $\rho:\mathbb Z^{\mathrm{od}}\to\mathbb N^{\mathrm{op}}$, with
$\rho(z)=\max(z,0)$ and the reversed-order maps.

Source: derived here. -/
def negativePrefixIndexRetraction : OrderDual ℤ ⥤ ℕᵒᵖ where
  obj z := op (z : ℤ).toNat
  map {z z'} f := (homOfLE (show (z' : ℤ).toNat ≤ (z : ℤ).toNat from by
    have h : (z' : ℤ) ≤ (z : ℤ) := leOfHom f
    omega)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Identity unit of the prefix-index adjunction.**

Regard $\mathbb N^{\mathrm{op}}$ and $\mathbb Z^{\mathrm{od}}$ as order categories. Let
$\nu(N)=N\in\mathbb Z$ and let $\rho(z)=\max(z,0)\in\mathbb N$. Their maps are the unique
reversed-order morphisms with these endpoints.

The unit is $\eta:\operatorname{id}\to\rho\nu$, with $\eta_N=1_N$ because $\rho(\nu(N))=N$.

Source: derived here. -/
def negativePrefixIndexUnit :
    𝟭 ℕᵒᵖ ⟶ negativePrefixIndex ⋙ negativePrefixIndexRetraction where
  app n := 𝟙 n
  naturality _ _ _ := Subsingleton.elim _ _

/-- **Original integer inequality as the index counit.**

Regard $\mathbb N^{\mathrm{op}}$ and $\mathbb Z^{\mathrm{od}}$ as order categories. Let
$\nu(N)=N\in\mathbb Z$ and let $\rho(z)=\max(z,0)\in\mathbb N$. Their maps are the unique
reversed-order morphisms with these endpoints.

The counit is $\varepsilon:\nu\rho\to\operatorname{id}$; its component is the unique arrow
$\max(z,0)\to z$ in $\mathbb Z^{\mathrm{od}}$.

Source: derived here. -/
def negativePrefixIndexCounit :
    negativePrefixIndexRetraction ⋙ negativePrefixIndex ⟶ 𝟭 (OrderDual ℤ) where
  app z := homOfLE (show (z : ℤ) ≤ Int.ofNat (z : ℤ).toNat from by omega)
  naturality _ _ _ := Subsingleton.elim _ _

/-- **Adjunction of the actual prefix-stage functors.**

Regard $\mathbb N^{\mathrm{op}}$ and $\mathbb Z^{\mathrm{od}}$ as order categories. Let
$\nu(N)=N\in\mathbb Z$ and let $\rho(z)=\max(z,0)\in\mathbb N$. Their maps are the unique
reversed-order morphisms with these endpoints.

The actual index functors satisfy $\nu\dashv\rho$, with the displayed unit and counit. Their
triangle identities hold in the thin order categories.

Source: derived here. -/
def negativePrefixIndexAdjunction : negativePrefixIndex ⊣ negativePrefixIndexRetraction where
  unit := negativePrefixIndexUnit
  counit := negativePrefixIndexCounit
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

/-- **Initiality of the actual natural-stage inclusion.**

Regard $\mathbb N^{\mathrm{op}}$ and $\mathbb Z^{\mathrm{od}}$ as order categories. Let
$\nu(N)=N\in\mathbb Z$ and let $\rho(z)=\max(z,0)\in\mathbb N$. Their maps are the unique
reversed-order morphisms with these endpoints.

The functor $\nu$ is initial, so restricting a diagram along $\nu$ preserves its limiting cones
whenever those limits exist.

Source: derived here. -/
instance negativePrefixIndex_initial : Functor.Initial negativePrefixIndex :=
  Functor.initial_of_adjunction negativePrefixIndexAdjunction

end CochainComplex.NegativeCyclic
