/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import MathlibExt.RepresentationTheory.FourierTransformFiniteGroup

/-!
# Complementary permutation coset caps

Block coset-cap predicates and their mass, Fourier, and irreducible-dimension conventions.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted

def blockSubgroup {X : Type*} (M : Set X) : Subgroup (Equiv.Perm X) :=
  fixingSubgroup (Equiv.Perm X) Mᶜ

def mass {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) : ℝ :=
  ∑ g, f g

noncomputable def fourierOperator {X V : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : {ρ : Representation ℂ (Equiv.Perm X) V //
      ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w})
    (f : Equiv.Perm X → ℝ) : Module.End ℂ V :=
  MathlibExt.RepresentationTheory.FourierTransformFiniteGroup.fourier ρ.val
    (fun g => (f g : ℂ))

noncomputable abbrev regularModule (n : ℕ) :=
  (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asModule

noncomputable abbrev IrreducibleIndex (n : ℕ) :=
  isotypicComponents (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n)

noncomputable instance (n : ℕ) : Fintype (IrreducibleIndex n) := by
  letI : IsNoetherian (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n) :=
    isNoetherian_of_tower ℂ inferInstance
  exact Fintype.ofFinite _

noncomputable def simpleSummand (n : ℕ) (lam : IrreducibleIndex n) :
    Submodule (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n) :=
  Classical.choose lam.property

noncomputable def irreducibleDimension (n : ℕ) (lam : IrreducibleIndex n) : ℕ :=
  Module.finrank ℂ (simpleSummand n lam)

noncomputable def C (u : {u : ℝ // 0 < u}) : ℝ :=
  sSup {a : ℝ | ∃ n : ℕ, 1 ≤ n ∧
    a = ∑ lam : IrreducibleIndex n, (irreducibleDimension n lam : ℝ) ^ (-u.val)}

open Classical in
/-- **Complementary permutation coset caps.** Let `X` be finite and partitioned into
`b > 0` nonempty, pairwise disjoint blocks `M i`. The requested cap predicates satisfy
`caps i f B ↔ ∀ g, ∑ h ∈ H i, f (g * h) ≤ B / [G : H i]`, where `G = Sym(X)` and
`H i` fixes every point outside `M i`. No positivity or normalization is imposed on `f`.

The specification also records mass as `∑ g, f g` and the unnormalized Fourier operator
as `∑ g, (f g : ℂ) • ρ g`, reusing the finite-group Fourier transform for each unitary
complex representation on a finite-dimensional inner-product space. Irreducibles of `S_n`
are indexed by the isotypic components of its left regular representation. The chosen
`simpleSummand n lam` is simple, lies in that component, and generates its isotypic type;
`d_λ` is its complex dimension, not the dimension of the whole component. For `u > 0`,
`C(u) = sup_{n ≥ 1} ∑ λ, d_λ^(-u)` uses the totalized real supremum without a boundedness
hypothesis.

Sources: [OAI.PartialPermutation model definitions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Model.lean#L9-L108)
and [the matching challenge statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/PartialPermutation.lean#L9-L111).
-/
def_wanted complementaryPermutationCosetCaps {X : Type*} [Fintype X] [DecidableEq X]
    (b : ℕ) (hb : 0 < b) (M : Fin b → Set X)
    (hM : ∀ i, (M i).Nonempty)
    (hdisjoint : Pairwise (fun i j => Disjoint (M i) (M j)))
    (hcover : (⋃ i, M i) = Set.univ) :
    {caps : Fin b → (Equiv.Perm X → ℝ) → ℝ → Prop //
      (∀ i (g : Equiv.Perm X), g ∈ blockSubgroup (M i) ↔
        ∀ x, x ∉ M i → g x = x) ∧
      (∀ i f B, caps i f B ↔ ∀ g : Equiv.Perm X,
        (∑ h : blockSubgroup (M i), f (g * h.val)) ≤
          B / ((blockSubgroup (M i)).index : ℝ)) ∧
      (∀ f : Equiv.Perm X → ℝ, mass f = ∑ g, f g) ∧
      (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
          [FiniteDimensional ℂ V]
          (ρ : {ρ : Representation ℂ (Equiv.Perm X) V //
            ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w})
          (f : Equiv.Perm X → ℝ),
        fourierOperator ρ f = ∑ g, (f g : ℂ) • ρ.val g) ∧
      (∀ n : ℕ, IrreducibleIndex n =
        ↥(isotypicComponents (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
          (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asModule)) ∧
      (∀ (n : ℕ) (lam : IrreducibleIndex n),
        IsSimpleModule (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (simpleSummand n lam) ∧
        simpleSummand n lam ≤ lam.val ∧
        lam.val = isotypicComponent (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
          (regularModule n) (simpleSummand n lam) ∧
        irreducibleDimension n lam = Module.finrank ℂ (simpleSummand n lam)) ∧
      (∀ u : {u : ℝ // 0 < u}, C u =
        sSup {a : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          a = ∑ lam : IrreducibleIndex n,
            (irreducibleDimension n lam : ℝ) ^ (-u.val)})}

end MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted
