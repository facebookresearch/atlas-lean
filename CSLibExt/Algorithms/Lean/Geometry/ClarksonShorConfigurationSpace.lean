/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sets

/-!
# Clarkson–Shor configuration spaces

A finite configuration space assigns each configuration a defining set and a disjoint killing set
of ground elements. A fixed bound limits the number of configurations with any one defining set.
The dimension is the maximum size of a defining set (zero when there are no configurations).
A configuration is active on a sample if the sample contains its defining set and avoids its
killing set. The degree of a sampled element counts the active configurations it helps define.
Adding a new element to a sample keeps exactly the active configurations not in conflict with it,
and adds those it helps define.

## References

* *Computational Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 8,
  "The Configuration Space Framework", Definition 8.3 (p. 79), Definition 8.4 (p. 80) and
  Lemma 8.6 (p. 84).
  <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf>
* Sariel Har-Peled, *Geometric Approximation Algorithms*, revised online Chapter 22,
  "Linear Programming in Low Dimensions", Definition 22.6.4 (p. 452), gives the corresponding
  defining and stopping sets for canonical cells. <https://sarielhp.org/book/chapters/lp.pdf>
-/

public section

namespace Cslib.Algorithms.Lean.Geometry.ClarksonShor

variable {α κ : Type*} [DecidableEq α]

/-- **Clarkson–Shor configuration space.** For a finite ground set `X : Finset α`, with
`DecidableEq α`, and a finite set of configuration labels `P : Finset κ`, the quadruple
`(X, P, D, K)` assigns every `Δ ∈ P` a defining set `D(Δ) ⊆ X` and a killing (conflict) set
`K(Δ) ⊆ X`. These sets are disjoint for each `Δ`. For every `A ⊆ X`, at most `B`
configurations have `D(Δ) = A`, with the natural number `B` supplied as a common bound.
Neither finite set is required to be nonempty. See the ETH Zürich *Computational Geometry*
notes (autumn 2013), Definition 8.3, p. 79. -/
structure ConfigurationSpace (X : Finset α) (P : Finset κ) (B : ℕ) where
  /-- **Defining set.** The subset of the ground set that defines a configuration. -/
  defining : P → Finset X
  /-- **Killing set.** The subset of the ground set in conflict with a configuration. -/
  killing : P → Finset X
  /-- **Disjoint defining and killing sets.** No element both defines and kills the same
  configuration. -/
  disjoint_defining_killing : ∀ Δ, Disjoint (defining Δ) (killing Δ)
  /-- **Defining-set multiplicity bound.** At most `B` configurations have the same given
  defining set, including when that set is empty. -/
  card_defining_fiber_le : ∀ A, (Finset.univ.filter fun Δ => defining Δ = A).card ≤ B

namespace ConfigurationSpace

variable {X : Finset α} {P : Finset κ} {B : ℕ} (S : ConfigurationSpace X P B)

/- The defining set of a constructed space is its supplied defining set. -/
@[simp] theorem defining_mk (D K : P → Finset X) (hDK hB) (Δ : P) :
    (ConfigurationSpace.mk (B := B) D K hDK hB).defining Δ = D Δ := rfl

/- The killing set of a constructed space is its supplied killing set. -/
@[simp] theorem killing_mk (D K : P → Finset X) (hDK hB) (Δ : P) :
    (ConfigurationSpace.mk (B := B) D K hDK hB).killing Δ = K Δ := rfl

/-- **Dimension of a configuration space.** The largest cardinality of a defining set in `S`,
or `0` if there are no configurations. See the ETH Zürich *Computational Geometry* notes
(autumn 2013), Definition 8.3, p. 79 (with the empty case made explicit). -/
def dimension : ℕ := Finset.univ.sup fun Δ => (S.defining Δ).card

/-- **Bounding the dimension.** The dimension of `S` is at most `d` if and only if every
configuration has at most `d` defining elements. The condition is vacuous for an empty `P`. -/
theorem dimension_le_iff {d : ℕ} : S.dimension ≤ d ↔ ∀ Δ, (S.defining Δ).card ≤ d := by
  simp [dimension, Finset.sup_le_iff]

/-- **Active configurations.** For a sample `R ⊆ X`, `T(R)` consists of the configurations
`Δ` such that `D(Δ) ⊆ R` and `K(Δ)` is disjoint from `R`. In particular, on the empty
sample exactly the configurations with no defining elements are active. See the ETH Zürich
*Computational Geometry* notes (autumn 2013), Definition 8.3, p. 79. -/
def active (R : Finset X) : Finset P :=
  Finset.univ.filter fun Δ => S.defining Δ ⊆ R ∧ Disjoint (S.killing Δ) R

/-- **Membership in the active set.** A configuration is in `T(R)` precisely when all of
its defining elements are in `R` and none of its killing elements are in `R`. -/
@[simp] theorem mem_active_iff {R : Finset X} {Δ : P} :
    Δ ∈ S.active R ↔ S.defining Δ ⊆ R ∧ Disjoint (S.killing Δ) R := by
  simp [active]

/-- **Degree in a sample.** For a sample `Q ⊆ X` and a sampled element `s : Q`,
`deg(s, Q)` counts the active configurations on `Q` whose defining sets contain `s`.
It is `0` if none qualify. See the ETH Zürich *Computational Geometry* notes (autumn 2013),
Definition 8.4, p. 80. -/
def degree (Q : Finset X) (s : Q) : ℕ :=
  ((S.active Q).filter fun Δ => (s : X) ∈ S.defining Δ).card

/-- **Counting degree directly.** To compute the degree of `s ∈ Q`, count all configurations
whose defining set contains `s` and lies in `Q`, and whose killing set is disjoint from `Q`. -/
theorem degree_eq_card_filter (Q : Finset X) (s : Q) :
    S.degree Q s = (Finset.univ.filter fun Δ =>
      (s : X) ∈ S.defining Δ ∧ S.defining Δ ⊆ Q ∧ Disjoint (S.killing Δ) Q).card := by
  unfold degree
  congr 1
  ext Δ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_active_iff]
  exact and_comm

/-- **Active configurations after adding one element.** Let $S = (X, \Pi, D, K)$ be a
configuration space, with ground set $X$, set of configurations $\Pi$, and, for each configuration
$\Delta$, its set $D(\Delta) \subseteq X$ of defining elements and its set $K(\Delta) \subseteq X$
of elements in conflict with it. For $Q \subseteq X$, let $T(Q)$ be the set of configurations
$\Delta$ with $D(\Delta) \subseteq Q$ and $K(\Delta) \cap Q = \emptyset$, the configurations
active with respect to $Q$, and for $s \in Q$, let $\deg(s, Q)$ be the number of configurations
of $T(Q)$ with $s$ in their defining set. Let $R \subseteq X$ and $y \in X \setminus R$. Then:
1. the configurations in $T(R)$ that are not in conflict with $y$ are exactly the configurations
   in $T(R \cup \{y\})$ that do not have $y$ in their defining set;
2. $|T(R)| - |\{\Delta \in T(R) : y \in K(\Delta)\}| = |T(R \cup \{y\})| - \deg(y, R \cup \{y\})$.

Source: *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013 (the version read: the
course's posting), Chapter 8, "The Configuration Space Framework", Lemma 8.6 and its proof
(p. 84), which is stated there for an element $y$ outside $R$, as in the sum before it (p. 83). -/
theorem active_insert_of_notMem {R : Finset X} {y : X} (hy : y ∉ R) :
    (S.active R).filter (fun Δ => y ∉ S.killing Δ) =
        (S.active (insert y R)).filter (fun Δ => y ∉ S.defining Δ) ∧
      ((S.active R).card : ℤ) - ((S.active R).filter fun Δ => y ∈ S.killing Δ).card =
        (S.active (insert y R)).card - S.degree (insert y R) ⟨y, Finset.mem_insert_self y R⟩ := by
  have h1 : (S.active R).filter (fun Δ => y ∉ S.killing Δ) =
      (S.active (insert y R)).filter (fun Δ => y ∉ S.defining Δ) := by
    ext Δ
    simp only [Finset.mem_filter, mem_active_iff, Finset.disjoint_insert_right]
    constructor
    · rintro ⟨⟨hD, hK⟩, hyK⟩
      exact ⟨⟨hD.trans (Finset.subset_insert y R), hyK, hK⟩, fun h => hy (hD h)⟩
    · rintro ⟨⟨hD, hyK, hK⟩, hyD⟩
      refine ⟨⟨fun z hz => ?_, hK⟩, hyK⟩
      rcases Finset.mem_insert.1 (hD hz) with rfl | h
      · exact absurd hz hyD
      · exact h
  refine ⟨h1, ?_⟩
  have hR := Finset.card_filter_add_card_filter_not (s := S.active R)
    (fun Δ => y ∈ S.killing Δ)
  have hRy := Finset.card_filter_add_card_filter_not (s := S.active (insert y R))
    (fun Δ => y ∈ S.defining Δ)
  have hdeg : S.degree (insert y R) ⟨y, Finset.mem_insert_self y R⟩ =
      ((S.active (insert y R)).filter fun Δ => y ∈ S.defining Δ).card := rfl
  rw [hdeg, ← hR, ← hRy, h1]
  omega

end ConfigurationSpace

end Cslib.Algorithms.Lean.Geometry.ClarksonShor
