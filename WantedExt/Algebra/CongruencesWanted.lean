/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.FiniteTypeAlgebra
public import Mathlib.Order.Defs.Unbundled

@[expose] public section

namespace MathlibExt.Algebra.CongruencesWanted

universe u v w

/-- **Congruences of an algebra.** The predicate on binary relations on a finite-type algebra
`A` holds exactly for equivalence relations compatible with every interpreted operation.
Compatibility includes every natural-number arity, including zero, and all pairs of tuples
whose corresponding coordinates are related. Finite type concerns the operation symbols;
the carrier need not be finite.

Sources: S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra* (1981),
Millennium Edition (2012 update), Chapter II, Definition 5.1,
https://doi.org/10.1007/978-1-4613-8130-3; A. M. Nurakunov and M. M. Stronkowski,
*Profiniteness in finitely generated varieties is undecidable*, J. Symbolic Logic 83 (2018),
1566–1578, Section 2 of arXiv:1712.09056v1, https://doi.org/10.1017/jsl.2017.89. -/
public def_wanted congruencePredicate (L : FirstOrder.Language.{u, v}) (A : Type w)
    [L.Structure A] [FirstOrder.Language.IsFiniteTypeAlgebra L A] :
    { P : (A → A → Prop) → Prop //
      ∀ θ : A → A → Prop, P θ ↔
        IsEquiv A θ ∧
          ∀ (n : ℕ) (ω : L.Functions n) (a b : Fin n → A),
            (∀ i : Fin n, θ (a i) (b i)) →
              θ (FirstOrder.Language.Structure.funMap ω a)
                (FirstOrder.Language.Structure.funMap ω b) }

end MathlibExt.Algebra.CongruencesWanted
