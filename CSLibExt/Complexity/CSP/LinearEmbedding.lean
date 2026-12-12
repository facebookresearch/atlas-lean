/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Operations

/-!
# Linear embeddings and semirich sets of triples

A set $H \subseteq A \times B \times C$, with coordinate projections $A_0$, $B_0$ and $C_0$,
admits a linear embedding when there are an abelian group and maps on $A_0$, $B_0$ and $C_0$, not
all constant, whose sum vanishes on every triple of $H$. It is semirich when every pair of
$A_0 \times B_0$ and every pair of $A_0 \times C_0$ extends to a triple of $H$. Bhangale, Khot and
Minzer use both properties for the satisfying triples of a $3$-ary predicate and for the supports
of distributions on triples.

## References

* A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC (2022),
  ECCC TR22-061; journal version: computational complexity 34 (2025), article 8.
-/

@[expose] public section

namespace Cslib.Complexity.CSP

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-- **Semirich sets of triples.** Let $H \subseteq A \times B \times C$ have coordinate
projections $A_0 = \{x : (x, y, z) \in H \text{ for some } y, z\}$, $B_0$ and $C_0$ (defined
likewise). $H$ is semirich if for all $x \in A_0$ and $y \in B_0$ some $z$ has $(x, y, z) \in H$,
and for all $x \in A_0$ and $z \in C_0$ some $y$ has $(x, y, z) \in H$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 2.2. -/
def IsSemirich (H : Set (A × B × C)) : Prop :=
  (∀ x ∈ Prod.fst '' H, ∀ y ∈ (fun t : A × B × C ↦ t.2.1) '' H, ∃ z, (x, y, z) ∈ H) ∧
    ∀ x ∈ Prod.fst '' H, ∀ z ∈ (fun t : A × B × C ↦ t.2.2) '' H, ∃ y, (x, y, z) ∈ H

/-- **Linear embeddings of sets of triples.** Let $H \subseteq A \times B \times C$ have
coordinate projections $A_0 = \{x : (x, y, z) \in H \text{ for some } y, z\}$, $B_0$ and $C_0$
(defined likewise). $H$ admits a linear embedding if there are an abelian group $(G, +)$, a type in
the universe of $A \times B \times C$, and maps $\sigma : A_0 \to G$, $\phi : B_0 \to G$ and
$\gamma : C_0 \to G$, not all constant (one of them takes two different values), such that
$\sigma(x) + \phi(y) + \gamma(z) = 0$ for every $(x, y, z) \in H$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 2.1. -/
def AdmitsLinearEmbedding (H : Set (A × B × C)) : Prop :=
  ∃ (G : Type (max u v w)) (_ : AddCommGroup G) (σ : Prod.fst '' H → G)
    (φ : (fun t : A × B × C ↦ t.2.1) '' H → G) (γ : (fun t : A × B × C ↦ t.2.2) '' H → G),
    ((∃ x x', σ x ≠ σ x') ∨ (∃ y y', φ y ≠ φ y') ∨ ∃ z z', γ z ≠ γ z') ∧
      ∀ (x : Prod.fst '' H) (y : (fun t : A × B × C ↦ t.2.1) '' H)
        (z : (fun t : A × B × C ↦ t.2.2) '' H),
        ((x : A), (y : B), (z : C)) ∈ H → σ x + φ y + γ z = 0

end Cslib.Complexity.CSP
