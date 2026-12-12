/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import MathlibExt.NumberTheory.MaximalUnramifiedValuation

/-!
# The residue field of the maximal unramified extension

For a field `K` complete for a rank-one discrete valuation `v` and a separable closure `Ks` of
`K`, the residue field of the maximal unramified subextension `K^ur` of `Ks/K` relative to the
valuation ring of `v` is a separable closure of the residue field `k` of `v`, and an algebraic
closure of `k` when `k` is perfect.
-/

@[expose] public section

namespace IntermediateField

/-- **The residue field of the maximal unramified extension.** Let `K` be a field complete for a
rank-one discrete valuation `v` with values in `Γ` (completeness for the uniform structure of
`v`, expressed with `WithVal v`), with valuation ring `𝒪_K = v.integer` and residue field `k`, let
`Ks` be a separable closure of `K`, and let `K^ur` be the maximal unramified subextension of
`Ks/K` relative to `𝒪_K` (`IntermediateField.maximalUnramifiedSubextension`). Let `w` be a
valuation on `K^ur` extending `v` (`Valuation.HasExtension v w`: the restriction of `w` to `K` is
equivalent to `v`), such as the unique extension with the same values of
`IntermediateField.maximalUnramifiedSubextension_valuation`. Then the residue field
`𝒪_{K^ur}/𝔪_{K^ur}` of `w` is a separable closure of `k`, through the map induced by
`𝒪_K → 𝒪_{K^ur}`; and if `k` is perfect, it is an algebraic closure of `k`.

Source: J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois Representations_ (book draft of
2022-05-26), §1.3.2, p. 24, state that the residue field of `K^ur` is an algebraic closure of
`k`; J. S. Milne, _Algebraic Number Theory_ (v3.08, 2020), Proposition 7.50 with its proof,
pp. 127–128, and footnote 10, p. 127, show that the finite unramified extensions of `K` inside an
algebraic extension correspond to the finite separable extensions of `k` inside its residue
field. The sources do not state the separable-closure form for an imperfect `k` in these words. -/
public theorem_wanted isSepClosure_residueField_maximalUnramifiedSubextension
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    (w : Valuation (maximalUnramifiedSubextension v.valuationSubring K Ks) Γ')
    [v.HasExtension w] :
    IsSepClosure (IsLocalRing.ResidueField v.integer) (IsLocalRing.ResidueField w.integer) ∧
      (PerfectField (IsLocalRing.ResidueField v.integer) →
        IsAlgClosure (IsLocalRing.ResidueField v.integer) (IsLocalRing.ResidueField w.integer))

end IntermediateField
