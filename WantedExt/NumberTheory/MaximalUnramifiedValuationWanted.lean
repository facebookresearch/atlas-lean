/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.WithVal
public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified

@[expose] public section

namespace IntermediateField

/-- **The valuation of the maximal unramified extension.** Let `K` be complete for the
rank-one discrete valuation `v`, let `π` be a uniformizer, and let `Ks` be a separable
closure of `K`. The maximal unramified subextension of `Ks/K` relative to the valuation
ring of `v` admits a unique valuation extending `v`. Its value group equals that of `v`,
it is rank-one discrete, and the image of `π` is a uniformizer.

Completeness is for the uniform structure induced by `v`, expressed using `WithVal v`.
Extension and uniqueness use exact restriction in the common ordered value codomain `Γ`,
fixing the normalization; value groups are compared as subgroups of `Γˣ`.

Sources: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
book draft of 2022-05-26, §1.3.2, p. 24; J. S. Milne, *Algebraic Number Theory*,
v3.08 (2020), Theorem 7.38, p. 123, and footnote 10, p. 127,
https://www.jmilne.org/math/CourseNotes/ANT.pdf. -/
public theorem_wanted maximalUnramifiedSubextension_valuation
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := maximalUnramifiedSubextension v.valuationSubring K Ks
    ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      (∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w) ∧
      w.valueGroup = v.valueGroup ∧
      ∃ hw : w.IsRankOneDiscrete,
        letI := hw
        w.IsUniformizer (algebraMap K Kur π)

end IntermediateField
