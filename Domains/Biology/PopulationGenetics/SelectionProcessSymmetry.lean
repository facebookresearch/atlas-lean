/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic

/-!
# Symmetries of a selection process preserve transition probabilities

A selection process (`SelectionProcess`) models selection between two alleles, `0` and `1`, at a
finite set `G` of genetic sites. A state is an allele `x g ∈ {0, 1}` at each site `g`. In state
`x`, a parentage map `α : G → G` and a mutation set `U ⊆ G` occur with probability `p x α U`, and
the next state (`SelectionProcess.next`) gives site `g` the allele of `α g`, switched if `g ∈ U`.
The fixation axiom asks for a site `g` and parentage maps `α₁, …, αₘ`, each with positive
probability in every state, whose composite sends every site to `g`. The transition probability
`P_{x → y}` (`SelectionProcess.transition`) is the probability that the pair `(α, U)` drawn in
state `x` produces `y`, and `P^{(m)}_{x → y}` is the entry of the `m`-th power of the transition
matrix (`SelectionProcess.transitionMatrix`).

A symmetry (`SelectionProcess.IsSymmetry`) is a permutation `σ` of the sites with
`p x α U = p x_σ (σ⁻¹ ∘ α ∘ σ) (σ⁻¹ U)`, where `x_σ = x ∘ σ`. The symmetries form a subgroup
`Sym(G, p)` of the permutations of `G` (`SelectionProcess.symmetryGroup`), and they preserve the
transition probabilities: `P_{x → y} = P_{x_σ → y_σ}` (`SelectionProcess.transition_comp_perm`),
and so the `m`-step ones (`SelectionProcess.transitionMatrix_pow_comp_perm`). Sites `g ∼ h` are
equivalent if some symmetry sends `g` to `h` (`SelectionProcess.Equivalent`); the classes are the
orbits of `Sym(G, p)` on `G`, and a transitive action makes all sites equivalent. The fixation
probability `ρ_x = lim_{m → ∞} P^{(m)}_{x → 1}` (`SelectionProcess.fixationProb`) satisfies
`ρ_x = ρ_{x_σ}`, so a single mutant has the same fixation probability at two equivalent sites.

## Main definitions

* `SelectionProcess G`: a selection process on the sites `G`.
* `SelectionProcess.next`, `SelectionProcess.transition`, `SelectionProcess.transitionMatrix`:
  the next state, the transition probabilities and the transition matrix.
* `SelectionProcess.IsSymmetry`, `SelectionProcess.symmetryGroup`: symmetries and the group
  `Sym(G, p)` they form.
* `SelectionProcess.Equivalent`: equivalent sites.
* `SelectionProcess.fixationProb`: the fixation probability `ρ_x`.

## Main results

* `SelectionProcess.transition_comp_perm`: `P_{x → y} = P_{x_σ → y_σ}` for every symmetry `σ`.
* `SelectionProcess.transitionMatrix_pow_comp_perm`: the same for `m`-step probabilities.
* `SelectionProcess.equivalence_equivalent`, `SelectionProcess.equivalent_iff_mem_orbit`:
  equivalence of sites is an equivalence relation whose classes are the orbits of `Sym(G, p)`.
* `SelectionProcess.equivalent_of_isPretransitive`: a transitive action makes all sites equivalent.
* `SelectionProcess.fixationProb_comp_perm`: `ρ_x = ρ_{x_σ}`.
* `SelectionProcess.fixationProb_single_eq_of_equivalent`: equal fixation probabilities of single
  mutants at equivalent sites.

## Implementation notes

Alleles are the elements of `Fin 2`, so the switched allele `1 - x g` is computed in `Fin 2`;
mutation sets are finsets of sites, and `σ⁻¹ U` is the image of `U` under `σ⁻¹`. The composite
`α₁ ∘ ⋯ ∘ αₘ` of the fixation axiom is the right fold of composition over a list of parentage
maps. The fixation probability is `limUnder atTop` of `P^{(m)}_{x → 1}`, the limit when it exists.
The source introduces `ρ_x` for selection processes without mutation, where the states `0` and
`1` are absorbing and `ρ_x` is the probability of eventual absorption in `1`; since symmetries
preserve every `m`-step transition probability, the statements about `ρ` here hold for every
selection process, and the sequences `P^{(m)}_{x → 1}` and `P^{(m)}_{x_σ → 1}` are equal, so one
converges to a limit exactly when the other does.

## References

* B. Allen, "Symmetry in models of natural selection", Journal of the Royal Society Interface 20
  (2023), 20230306, doi:10.1098/rsif.2023.0306; numbering of arXiv:2307.06495v1 (the version
  read): Sections 2–4, the definition of symmetry, Theorem 1 and Lemma 1.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SelectionProcessSymmetry

open Filter Topology

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- **Selection process.** A selection process on a finite set `G` of genetic sites, each holding
allele `0` or `1`, assigns to each state `x ∈ {0, 1}^G` a joint probability distribution
`p x α U` over parentage maps `α : G → G` and mutation sets `U ⊆ G`, and satisfies the fixation
axiom: there are a site `g` and parentage maps `α₁, …, αₘ` such that, for every `k` and every
state `x`, `α_k` has positive probability `p_x(α_k) = ∑_U p x α_k U` in state `x`, and
`α₁ ∘ ⋯ ∘ αₘ (h) = g` for every site `h`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Sections
2.1–2.3, pp. 4–5. -/
structure SelectionProcess (G : Type*) [Fintype G] [DecidableEq G] where
  /-- The probability `p x α U` that parentage map `α` and mutation set `U` occur in state `x`. -/
  prob : (G → Fin 2) → (G → G) → Finset G → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ x α U, 0 ≤ prob x α U
  /-- In each state, the probabilities sum to `1`. -/
  sum_prob : ∀ x, ∑ α, ∑ U, prob x α U = 1
  /-- The fixation axiom. -/
  fixation : ∃ (g : G) (l : List (G → G)),
    (∀ β ∈ l, ∀ x, 0 < ∑ U, prob x β U) ∧ ∀ h, l.foldr (· ∘ ·) id h = g

namespace SelectionProcess

variable (P : SelectionProcess G)

/-- **Next state of a selection process.** If parentage map `α` and mutation set `U` occur in
state `x`, the next state `x'` has `x'_g = x_{α(g)}` for `g ∉ U` and `x'_g = 1 - x_{α(g)}` for
`g ∈ U`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 2.4,
Eq. (2.1), p. 5. -/
def next (x : G → Fin 2) (α : G → G) (U : Finset G) : G → Fin 2 :=
  fun g => if g ∈ U then 1 - x (α g) else x (α g)

/-- **Transition probabilities of a selection process.** The probability `P_{x → y}` that the
selection Markov chain of `P` moves from state `x` to state `y` is the sum of `p x α U` over the
parentage maps `α` and mutation sets `U` whose next state from `x` is `y`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 2.4,
p. 5, and Section 3.4, p. 9. -/
def transition (x y : G → Fin 2) : ℝ :=
  ∑ α, ∑ U, if next x α U = y then P.prob x α U else 0

/-- **Transition matrix of a selection process.** The matrix indexed by the states whose entry
at `(x, y)` is the transition probability `P_{x → y}`. We write `P^{(m)}_{x → y}` for the entry at
`(x, y)` of its `m`-th power, the `m`-step transition probability.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 3.4,
p. 9. -/
def transitionMatrix : Matrix (G → Fin 2) (G → Fin 2) ℝ :=
  Matrix.of P.transition

/-- **Symmetry of a selection process.** A permutation `σ` of the sites is a symmetry of the
selection process `P` with probabilities `p` when `p x α U = p x_σ (σ⁻¹ ∘ α ∘ σ) (σ⁻¹ U)` for
every state `x`, parentage map `α` and mutation set `U`, where `x_σ = x ∘ σ`, that is,
`(x_σ)_g = x_{σ(g)}`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 3.1,
the definition and Eq. (3.1), p. 6. -/
def IsSymmetry (σ : Equiv.Perm G) : Prop :=
  ∀ x α U, P.prob x α U = P.prob (x ∘ σ) (σ.symm ∘ α ∘ σ) (U.map σ.symm.toEmbedding)

/-- **The symmetry group of a selection process.** The symmetries of the selection process `P`
form a subgroup `Sym(G, p)` of the group of permutations of the sites.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Lemma 1,
Section 3.2, p. 7, and Appendix A, p. 15. -/
def symmetryGroup : Subgroup (Equiv.Perm G) where
  carrier := {σ | P.IsSymmetry σ}
  one_mem' := by
    intro x α U
    simp [Equiv.Perm.one_def]
  mul_mem' := by
    intro σ τ hσ hτ x α U
    rw [hσ x α U, hτ (x ∘ σ) _ _]
    congr 1
    ext g
    simp
  inv_mem' := by
    intro σ hσ x α U
    have h := hσ (x ∘ σ.symm) (σ ∘ α ∘ σ.symm) (U.map σ.toEmbedding)
    have e1 : x ∘ ⇑σ.symm ∘ ⇑σ = x := by
      ext g
      simp
    have e2 : ⇑σ.symm ∘ (⇑σ ∘ α ∘ ⇑σ.symm) ∘ ⇑σ = α := by
      ext g
      simp
    have e3 : (U.map σ.toEmbedding).map σ.symm.toEmbedding = U := by
      simp [Finset.map_map]
    rw [Function.comp_assoc, e1, e2, e3] at h
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
    exact h.symm

/-- **Membership in the symmetry group.** A permutation of the sites lies in the symmetry group
`Sym(G, p)` of the selection process `P` exactly when it is a symmetry of `P`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 3.2,
p. 7. -/
@[simp]
theorem mem_symmetryGroup {σ : Equiv.Perm G} : σ ∈ P.symmetryGroup ↔ P.IsSymmetry σ :=
  Iff.rfl

omit [Fintype G] in
/-- The next state from `x_σ` under the conjugated pair is the permuted next state from `x`. -/
private theorem next_comp_perm (σ : Equiv.Perm G) (x : G → Fin 2) (α : G → G) (U : Finset G) :
    next (x ∘ σ) (σ.symm ∘ α ∘ σ) (U.map σ.symm.toEmbedding) = next x α U ∘ σ := by
  ext g
  simp [next, Finset.mem_map_equiv]

/-- **Symmetries preserve transition probabilities.** For every symmetry `σ` of the selection
process `P` and all states `x` and `y`, `P_{x → y} = P_{x_σ → y_σ}`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Theorem 1,
Section 3.4, p. 9. -/
theorem transition_comp_perm {σ : Equiv.Perm G} (hσ : σ ∈ P.symmetryGroup) (x y : G → Fin 2) :
    P.transition x y = P.transition (x ∘ σ) (y ∘ σ) := by
  have hinj : ∀ z w : G → Fin 2, z ∘ σ = w ∘ σ ↔ z = w := fun z w =>
    σ.surjective.injective_comp_right.eq_iff
  unfold transition
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm σ.symm) _ _ fun α => ?_
  refine Fintype.sum_equiv (Equiv.finsetCongr σ.symm) _ _ fun U => ?_
  have hα : (Equiv.arrowCongr σ.symm σ.symm) α = σ.symm ∘ α ∘ σ := by
    ext g
    simp [Equiv.arrowCongr_apply]
  rw [hα, Equiv.finsetCongr_apply, next_comp_perm, ← hσ x α U]
  exact if_congr (hinj _ _).symm rfl rfl

/-- The permutation `z ↦ z ∘ σ` of the states. -/
private def permState (σ : Equiv.Perm G) : (G → Fin 2) ≃ (G → Fin 2) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv z := by
    ext g
    simp
  right_inv z := by
    ext g
    simp

/-- **Symmetries preserve `m`-step transition probabilities.** For every symmetry `σ` of the
selection process `P`, every `m` and all states `x` and `y`,
`P^{(m)}_{x_σ → y_σ} = P^{(m)}_{x → y}`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 3.4,
p. 9. -/
theorem transitionMatrix_pow_comp_perm {σ : Equiv.Perm G} (hσ : σ ∈ P.symmetryGroup) (m : ℕ)
    (x y : G → Fin 2) :
    (P.transitionMatrix ^ m) (x ∘ σ) (y ∘ σ) = (P.transitionMatrix ^ m) x y := by
  induction m generalizing y with
  | zero =>
    have hinj : x ∘ σ = y ∘ σ ↔ x = y := σ.surjective.injective_comp_right.eq_iff
    simp only [pow_zero, Matrix.one_apply, hinj]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (permState σ) _ _ fun w => ?_
    change _ = (P.transitionMatrix ^ m) (x ∘ σ) (w ∘ σ) * P.transitionMatrix (w ∘ σ) (y ∘ σ)
    rw [ih w]
    simp only [transitionMatrix, Matrix.of_apply, ← P.transition_comp_perm hσ]

/-- **Equivalent sites.** Sites `g` and `h` of the selection process `P` are equivalent, `g ∼ h`,
when some symmetry `σ` of `P` has `σ(g) = h`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 4,
p. 9. -/
def Equivalent (g h : G) : Prop :=
  ∃ σ ∈ P.symmetryGroup, σ g = h

/-- **Equivalence of sites is an equivalence relation.** The relation `g ∼ h` of the selection
process `P` is reflexive, symmetric and transitive.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 4,
p. 9. -/
theorem equivalence_equivalent : Equivalence P.Equivalent where
  refl g := ⟨1, P.symmetryGroup.one_mem, rfl⟩
  symm := by
    rintro g h ⟨σ, hσ, rfl⟩
    exact ⟨σ⁻¹, P.symmetryGroup.inv_mem hσ, by simp⟩
  trans := by
    rintro g h k ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    exact ⟨τ * σ, P.symmetryGroup.mul_mem hτ hσ, rfl⟩

/-- **The classes of equivalent sites are the orbits of the symmetry group.** Sites `g` and `h`
of the selection process `P` are equivalent exactly when `h` lies in the orbit of `g` under the
action of `Sym(G, p)` on the sites.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 4,
p. 9. -/
theorem equivalent_iff_mem_orbit (g h : G) :
    P.Equivalent g h ↔ h ∈ MulAction.orbit P.symmetryGroup g := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, σ.2, rfl⟩

/-- **A transitive symmetry group makes all sites equivalent.** If the symmetry group
`Sym(G, p)` of the selection process `P` acts transitively on the sites, any two sites are
equivalent.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 4,
p. 10. -/
theorem equivalent_of_isPretransitive [MulAction.IsPretransitive P.symmetryGroup G] (g h : G) :
    P.Equivalent g h := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq P.symmetryGroup g h
  exact ⟨σ, σ.2, hσ⟩

/-- **Fixation probability.** The fixation probability of the selection process `P` from the
state `x` is `ρ_x = lim_{m → ∞} P^{(m)}_{x → 1}`, the limit of the `m`-step transition
probabilities from `x` to the state `1` with allele `1` at every site; when that limit does not
exist, `ρ_x` is an unspecified real number.

Source: introduced here, for the fixation probability of B. Allen (Symmetry in models of natural
selection, Journal of the Royal Society Interface 20 (2023), 20230306; numbering of
arXiv:2307.06495v1, the version read: Section 4, p. 10), which is stated there for selection
processes without mutation, as the probability of eventual absorption in the state `1`. -/
noncomputable def fixationProb (x : G → Fin 2) : ℝ :=
  limUnder atTop fun m => (P.transitionMatrix ^ m) x fun _ => 1

/-- **Symmetries preserve fixation probabilities.** For every symmetry `σ` of the selection
process `P` and every state `x`, `ρ_{x_σ} = ρ_x`; moreover, for every real `ρ`,
`P^{(m)}_{x_σ → 1} → ρ` as `m → ∞` exactly when `P^{(m)}_{x → 1} → ρ`.

Source's version: Allen writes `ρ_x = ρ_{x_σ}` for a selection process without mutation
(`p x α U = 0` unless `U = ∅`), for the state `x` with allele `1` at a site `h` only and a symmetry
`σ` with `σ(g) = h`, where `ρ_x` is the probability of eventual absorption in the state `1`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 4,
pp. 9–10. -/
theorem fixationProb_comp_perm {σ : Equiv.Perm G} (hσ : σ ∈ P.symmetryGroup) (x : G → Fin 2) :
    P.fixationProb (x ∘ σ) = P.fixationProb x ∧
      ∀ ρ : ℝ, Tendsto (fun m => (P.transitionMatrix ^ m) (x ∘ σ) fun _ => 1) atTop (𝓝 ρ) ↔
        Tendsto (fun m => (P.transitionMatrix ^ m) x fun _ => 1) atTop (𝓝 ρ) := by
  have h : (fun m => (P.transitionMatrix ^ m) (x ∘ σ) fun _ => 1) =
      fun m => (P.transitionMatrix ^ m) x fun _ => 1 :=
    funext fun m => P.transitionMatrix_pow_comp_perm hσ m x fun _ => 1
  refine ⟨?_, fun ρ => by rw [h]⟩
  simp only [fixationProb, h]

/-- **Single mutants at equivalent sites have equal fixation probabilities.** If sites `g` and `h`
of the selection process `P` are equivalent, the fixation probability from the state with allele
`1` at `g` only equals the fixation probability from the state with allele `1` at `h` only.

Source's version: Allen states this for selection processes without mutation, where the fixation
probability is the probability of eventual absorption in the state `1`.

Source: B. Allen, Symmetry in models of natural selection, Journal of the Royal Society
Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Section 4,
pp. 9–10. -/
theorem fixationProb_single_eq_of_equivalent {g h : G} (hgh : P.Equivalent g h) :
    P.fixationProb (fun l => if l = g then 1 else 0) =
      P.fixationProb (fun l => if l = h then 1 else 0) := by
  obtain ⟨σ, hσ, rfl⟩ := hgh
  have e : ((fun l => if l = σ g then 1 else 0) ∘ σ : G → Fin 2) =
      fun l => if l = g then 1 else 0 := by
    ext l
    simp [σ.injective.eq_iff]
  rw [← e]
  exact (P.fixationProb_comp_perm hσ _).1

end SelectionProcess

end Domains.Biology.PopulationGenetics.SelectionProcessSymmetry
