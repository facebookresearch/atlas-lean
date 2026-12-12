/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/OAI/RepresentationTheory/PartialPermutation/Model.lean`, lines 9–108, and the same
definitions and statement in `lean/ComparatorChallenges/PartialPermutation.lean`, lines 9–108
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
The source files and the repository's license file name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: `blockSubgroup` and `IrreducibleIndex`, kept under those names (the index
here over Mathlib's left regular representation, `regularModule`, in place of `regularRep`);
the finiteness instances `components_finite` and `irreducibleIndex_fintype`, restated as the
`Fintype (IrreducibleIndex n)` instance; `IsUnitary`, `complexFourier`, `mass`, `LeftCosetCap`,
`irreducibleDegree` (with `componentSimple` and `irreducibleSpace`) and
`symmetricDegreeConstant` (with `inverseDegreeSum` and `symmetricInverseDegreeSum`), restated
as the unitarity condition and the fields `fourier`, `mass`, `caps`, `d` and `C` of
`CosetCapSetup` with their specifications; and the block hypotheses of
`ComplementaryCosetsFiniteStatement`, restated as those of `complementaryPermutationCosetCaps`.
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

universe w

namespace MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted

def blockSubgroup {X : Type*} (M : Set X) : Subgroup (Equiv.Perm X) :=
  fixingSubgroup (Equiv.Perm X) Mᶜ

noncomputable abbrev regularModule (n : ℕ) :=
  (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asModule

noncomputable abbrev IrreducibleIndex (n : ℕ) :=
  isotypicComponents (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n)

noncomputable instance (n : ℕ) : Fintype (IrreducibleIndex n) := by
  letI : IsNoetherian (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n) :=
    isNoetherian_of_tower ℂ inferInstance
  exact Fintype.ofFinite _

-- The bundle of cap predicates, mass, Fourier operators, irreducible dimensions and `C(u)`,
-- each field pinned by its formula on the bundle's own fields.
open Classical in
structure CosetCapSetup.{u, v} {X : Type u} [Fintype X] [DecidableEq X] {b : ℕ}
    (M : Fin b → Set X) where
  caps : Fin b → (Equiv.Perm X → ℝ) → ℝ → Prop
  mass : (Equiv.Perm X → ℝ) → ℝ
  fourier : ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V],
    {ρ : Representation ℂ (Equiv.Perm X) V //
      ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w} →
    (Equiv.Perm X → ℝ) → Module.End ℂ V
  d : ∀ n : ℕ, IrreducibleIndex n → ℕ
  C : {u : ℝ // 0 < u} → ℝ
  caps_spec : ∀ i f B, caps i f B ↔ ∀ g : Equiv.Perm X,
    (∑ h : blockSubgroup (M i), f (g * h.val)) ≤
      B / ((blockSubgroup (M i)).index : ℝ)
  mass_spec : ∀ f, mass f = ∑ g, f g
  fourier_spec : ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V]
      (ρ : {ρ : Representation ℂ (Equiv.Perm X) V //
        ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w})
      (f : Equiv.Perm X → ℝ),
    fourier V ρ f = ∑ g, (f g : ℂ) • ρ.val g
  d_spec : ∀ (n : ℕ) (lam : IrreducibleIndex n),
    ∃ T : Submodule (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n),
      IsSimpleModule (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) T ∧
      lam.val = isotypicComponent (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
        (regularModule n) T ∧
      d n lam = Module.finrank ℂ T
  C_spec : ∀ u : {u : ℝ // 0 < u}, C u =
    sSup {a : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      a = ∑ lam : IrreducibleIndex n, (d n lam : ℝ) ^ (-u.val)}

/-- **Complementary permutation coset caps.** Let `X` be finite and partitioned into
`b > 0` nonempty, pairwise disjoint blocks `M i`. Put `G = Sym(X)`, and let `H i` be the
subgroup of permutations fixing every point outside `M i`. The setup bundles five
conventions, each fixed by its formula.

The cap predicates satisfy
`caps i f B ↔ ∀ g, ∑ h ∈ H i, f (g * h) ≤ B / [G : H i]`; no positivity or normalization
is imposed on `f`. The mass of `f` is `∑ g, f g`. At each unitary complex representation
`ρ` on a finite-dimensional inner-product space, the Fourier operator is the unnormalized
`∑ g, (f g : ℂ) • ρ g`.

Irreducibles of `S_n` are indexed by the isotypic components of its left regular
representation. For each such component `λ`, `d_λ` is the complex dimension of a simple
submodule whose isotypic component is `λ`, not the dimension of `λ` itself. For `u > 0`,
`C(u) = sup_{n ≥ 1} ∑ λ, d_λ^(-u)` is the totalized real supremum, with no boundedness
hypothesis.

Sources: [OAI.PartialPermutation model definitions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Model.lean#L9-L108)
and [the matching challenge statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/PartialPermutation.lean#L9-L111).
-/
def_wanted complementaryPermutationCosetCaps {X : Type*} [Fintype X] [DecidableEq X]
    (b : ℕ) (hb : 0 < b) (M : Fin b → Set X)
    (hM : ∀ i, (M i).Nonempty)
    (hdisjoint : Pairwise (fun i j => Disjoint (M i) (M j)))
    (hcover : (⋃ i, M i) = Set.univ) :
    CosetCapSetup.{_, w} M

end MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted
