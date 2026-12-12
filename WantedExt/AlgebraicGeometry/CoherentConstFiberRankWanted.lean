/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.Variety
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# A coherent sheaf with constant fibre dimension is locally free

Statement of the ATLAS planned page: over a variety, a coherent sheaf whose fibres at
closed points all have the same dimension is locally free of that rank.
-/

@[expose] public section

universe u v₁ u₁

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TensorProduct

namespace SheafOfModules

class IsLocallyFreeOfRank {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (M : SheafOfModules.{u} R) (n : ℕ) : Prop where
  exists_data : ∃ q : M.LocalGeneratorsData.{u₁},
    q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I ∧ Nat.card (q.generators i).I = n

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

noncomputable abbrev fiber {V : Scheme.{u}} (M : V.Modules) (v : V) : Type u :=
  IsLocalRing.ResidueField (V.presheaf.stalk v) ⊗[V.presheaf.stalk v]
    ↑(TopCat.Presheaf.stalk ((Scheme.Modules.toPresheafOfModules V).obj M).presheaf v)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

/-- **A coherent sheaf with constant fibre dimension is locally free.** Let $V$ be a variety
over a field $k$ and $\mathcal{M}$ a coherent $\mathcal{O}_V$-module, coherence being stated
as finite presentation (`SheafOfModules.IsFinitePresentation`), which agrees with coherence
on the Noetherian scheme $V$. For a closed point $v$ of $V$, write $\mathcal{M}(v)$ for the
fibre $\mathcal{M}_v \otimes_{\mathcal{O}_{V,v}} \kappa(v)$. If
$\dim_{\kappa(v)} \mathcal{M}(v) = n$ for every closed point $v$ of $V$, then $\mathcal{M}$
is locally free of rank $n$.
Source: J. S. Milne, *Algebraic Geometry*, course notes v5.10, Ch. 13 ("In this chapter,
$k$ is an arbitrary field"), Prop. 13.1. -/
theorem_wanted isLocallyFree_of_coherent_of_constFiberRank (k : Type u) [Field k]
    (V : Scheme.{u}) [V.Over (Spec (CommRingCat.of k))] [IsVariety k V]
    (M : V.Modules) [M.IsFinitePresentation] (n : ℕ)
    (hconst : ∀ v : V, IsClosed ({v} : Set V) →
      Module.finrank (IsLocalRing.ResidueField (V.presheaf.stalk v)) (M.fiber v) = n) :
    M.IsLocallyFreeOfRank n

end AlgebraicGeometry

end
