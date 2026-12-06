/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Character
public import MathlibExt.RepresentationTheory.RepresentationMultiplicity

/-!
# Frobenius–Schur indicator of an irreducible complex representation
-/

@[expose] public section

namespace CharacterTheory

universe uG uV

/-- A complex bilinear form preserved by the action of a representation. -/
def IsInvariantBilinForm
    {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (B : LinearMap.BilinForm ℂ V) : Prop :=
  ∀ (g : G) (v w : V), B (ρ g v) (ρ g w) = B v w

/-- A complex representation has complex type when it is not equivalent to its dual. -/
def IsComplexType
    {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ¬Nonempty (Representation.Equiv ρ ρ.dual)

/-- A complex representation has real type when it admits a nondegenerate symmetric
invariant complex bilinear form. -/
def IsRealType
    {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ B : LinearMap.BilinForm ℂ V, B.Nondegenerate ∧ B.IsSymm ∧ IsInvariantBilinForm ρ B

/-- A complex representation has quaternionic type when it admits a nondegenerate alternating
invariant complex bilinear form. Over `ℂ`, alternation is equivalent to skew-symmetry
(`LinearMap.isAlt_iff_eq_neg_flip`). -/
def IsQuaternionicType
    {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ B : LinearMap.BilinForm ℂ V, B.Nondegenerate ∧ B.IsAlt ∧ IsInvariantBilinForm ρ B

/-- **Frobenius–Schur indicator and the three representation types.** Every irreducible
finite-dimensional complex representation of a finite group has exactly one of complex,
real or quaternionic type. Its Frobenius–Schur indicator is the unique integer equal to
`0`, `1` or `-1` according to these respective types. The range condition and the three
biconditionals express exhaustiveness and mutual exclusivity of the types.

Sources: P. Etingof et al., *Introduction to representation theory*, January 10, 2011,
<https://math.mit.edu/~etingof/replect.pdf>, Section 4.1 and Definition 4.3, p. 47;
for the classification, Section 3.4, p. 36, Proposition 1.16 and Corollary 1.17, pp. 8–9,
the hint to Problem 4.1, p. 47, and the proof of Theorem 4.4, pp. 47–48.
V. Serganova, *Representation theory*, week 5,
<https://math.berkeley.edu/~serganov/math252/notes5.pdf>, Lemma 1.1, Corollary 1.2
and Lemma 1.3, pp. 1–2. -/
theorem_wanted frobenius_schur_indicator
    {G : Type uG} [Group G] [Fintype G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∃! indicator : ℤ,
      (indicator = 0 ∨ indicator = 1 ∨ indicator = -1) ∧
        (indicator = 0 ↔ IsComplexType ρ) ∧
        (indicator = 1 ↔ IsRealType ρ) ∧
        (indicator = -1 ↔ IsQuaternionicType ρ)

end CharacterTheory

end
