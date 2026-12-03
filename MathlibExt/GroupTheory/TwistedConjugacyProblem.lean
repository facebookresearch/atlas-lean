/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.TwistedConjugacy

/-!
# Twisted conjugacy decision problems

The group is presented for computation by a surjection from a finitely generated free group.
The algorithms read signed words, not elements of an abstract group or automorphisms as data.
Both problems use the existing twisted conjugacy setoid: replacing a witness by its inverse
identifies its convention with `v = (φ x)⁻¹ * u * x` for some `x`.

## References

* O. Bogopolski, A. Martino and E. Ventura, *Orbit decidability and the conjugacy problem for
  some extensions of groups*, Trans. Amer. Math. Soc. 362 (2010), 2003–2036,
  [arXiv:0712.3104v1](https://arxiv.org/abs/0712.3104v1), §§1–2, especially p. 4 for the
  fixed and uniform problems and the encoding by images of generators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwistedConjugacy

variable {G : Type*} [Group G] {n : ℕ}

/-- **Fixed-automorphism twisted conjugacy problem.** For a fixed automorphism `φ`, this problem
is solvable if the word evaluation map `π` is surjective and a computable predicate on pairs of
signed words decides whether their values lie in the same `φ`-twisted conjugacy class. -/
def FixedProblemSolvable (π : FreeGroup (Fin n) →* G) (φ : MulAut G) : Prop :=
  Function.Surjective π ∧
    ComputablePred fun uv : List (Fin n × Bool) × List (Fin n × Bool) ↦
      Quotient.mk (twistedConjugacySetoid φ) (π (FreeGroup.mk uv.1)) =
        Quotient.mk (twistedConjugacySetoid φ) (π (FreeGroup.mk uv.2))

/-- **Uniform twisted conjugacy problem.** This problem is solvable if `π` is surjective and
one partial computable Boolean procedure decides twisted conjugacy for all automorphisms.
For each automorphism, the procedure must return the correct answer on every code of length `n`
whose word values give that automorphism's generator images, and on every pair of signed input
words. The procedure need not halt or return any particular Boolean on an invalid code. -/
def UniformProblemSolvable (π : FreeGroup (Fin n) →* G) : Prop :=
  Function.Surjective π ∧
    ∃ solve : List (List (Fin n × Bool)) × (List (Fin n × Bool) × List (Fin n × Bool)) → Part Bool,
      Partrec solve ∧
        ∀ (φ : MulAut G) (images : List (List (Fin n × Bool))), images.length = n →
          (∀ i : Fin n, π (FreeGroup.mk ((images[i.val]?).getD [])) = φ (π (FreeGroup.of i))) →
          ∀ uv, ∃ b ∈ solve (images, uv), b = true ↔
            Quotient.mk (twistedConjugacySetoid φ) (π (FreeGroup.mk uv.1)) =
              Quotient.mk (twistedConjugacySetoid φ) (π (FreeGroup.mk uv.2))

end MathlibExt.GroupTheory.TwistedConjugacy
