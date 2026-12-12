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

## References

* *Computational Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 8,
  "The Configuration Space Framework", Definition 8.3 (p. 79) and Definition 8.4 (p. 80).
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

/-- When inserting a new element, the active configurations that survive are exactly the
new sample's active configurations that do not use the inserted element as a definer.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.6 and its proof. -/
theorem active_insert_survivors (R : Finset X) (y : X) (hyR : y ∉ R) :
    (S.active R).filter (fun Δ => y ∉ S.killing Δ) =
      (S.active (insert y R)).filter (fun Δ => y ∉ S.defining Δ) := by
  ext Δ
  simp only [Finset.mem_filter, mem_active_iff, Finset.disjoint_left, Finset.subset_iff,
    Finset.mem_insert]
  constructor
  · rintro ⟨⟨hd, hk⟩, hy⟩
    refine ⟨⟨fun a ha => Or.inr (hd ha), ?_⟩, fun h => hyR (hd h)⟩
    intro a ha hs
    rcases hs with rfl | hs
    · exact hy ha
    · exact hk ha hs
  · rintro ⟨⟨hd, hk⟩, hy⟩
    refine ⟨⟨fun a ha => ?_, fun a ha hs => hk ha (Or.inr hs)⟩,
      fun hyK => hk hyK (Or.inl rfl)⟩
    rcases hd ha with rfl | hR
    · exact (hy ha).elim
    · exact hR

/-- Inserting `y ∉ R` leaves equally many configurations after subtracting conflicting old
configurations and after subtracting the degree of `y` from the new active count.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.6. -/
theorem card_active_insert_sub_degree (R : Finset X) (y : X) (hyR : y ∉ R) :
    (S.active R).card - ((S.active R).filter fun Δ => y ∈ S.killing Δ).card =
      (S.active (insert y R)).card - S.degree (insert y R) ⟨y, Finset.mem_insert_self _ _⟩ := by
  have hsurv := congrArg Finset.card (S.active_insert_survivors R y hyR)
  have hkill := Finset.card_filter_add_card_filter_not (s := S.active R)
    (fun Δ => y ∈ S.killing Δ)
  have hdef := Finset.card_filter_add_card_filter_not (s := S.active (insert y R))
    (fun Δ => y ∈ S.defining Δ)
  unfold degree
  dsimp only
  omega

end ConfigurationSpace

end Cslib.Algorithms.Lean.Geometry.ClarksonShor
