/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Uchida's theorem for global function fields

Every topological group isomorphism between absolute Galois groups of two global function
fields is induced by a unique isomorphism between their separable closures that sends one
function field to the other. Together with the Neukirch–Uchida theorem for number fields,
this completes the birational anabelian theorem for all global fields.

References:
* Kôji Uchida, *Isomorphisms of Galois groups of algebraic function fields*,
  Annals of Mathematics 106 (1977), no. 3, 589–598.
  https://doi.org/10.2307/1971069
* Jürgen Neukirch, Alexander Schmidt, Kay Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Chapter XII, Theorem 12.2.2.
  https://doi.org/10.1007/978-3-540-37889-1
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.UchidaGlobalFunctionFieldWanted

/-- **Uchida's theorem for global function fields.** Let $K_1$ and $K_2$ be global function
fields over finite constant fields $F_1$ and $F_2$ with separable closures $K_1^s$ and $K_2^s$,
and let $\varphi \colon \mathrm{Gal}(K_1^s/K_1) \to \mathrm{Gal}(K_2^s/K_2)$ be a group
isomorphism that is a homeomorphism for the Krull topologies. Then there is a unique field
isomorphism $\sigma \colon K_2^s \to K_1^s$ that maps the image of $K_2$ in $K_2^s$ onto the
image of $K_1$ in $K_1^s$ and satisfies
$\varphi(g) = \sigma^{-1} \circ g \circ \sigma$ for every $g \in \mathrm{Gal}(K_1^s/K_1)$.
A global function field is formalized as `FunctionField F K` (a finite extension of the
rational function field $F(X)$) over a finite field $F$; over a finite (hence perfect)
constant field this is the same as a finitely generated extension of transcendence degree $1$.

Sources: Kôji Uchida, *Isomorphisms of Galois groups of algebraic function fields*, Annals of
Mathematics 106 (1977), no. 3, 589–598, Main Theorem
(https://doi.org/10.2307/1971069); Jürgen Neukirch, Alexander Schmidt, Kay Wingberg,
*Cohomology of Number Fields*, 2nd ed., Chapter XII, Theorem 12.2.2
(https://doi.org/10.1007/978-3-540-37889-1). -/
public theorem_wanted uchida_global_function_field
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ) :
    ∃! σ : K₂' ≃+* K₁', (algebraMap K₂ K₂').range.map σ.toRingHom = (algebraMap K₁ K₁').range ∧
      ∀ g : Gal(K₁'/K₁), ϕ g = σ.trans (g.toRingEquiv.trans σ.symm)

end WantedExt.AlgebraicGeometry.UchidaGlobalFunctionFieldWanted
