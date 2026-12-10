/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.ImpartialNomination
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity

/-!
# Randomized nomination rules and symmetrization

Holzman and Moulin's randomized nomination rules: at each nomination profile, a lottery over the
agents decides who wins the prize. This module defines randomized nomination rules
(`RandomizedRule`, with the lotteries as Mathlib's standard simplex `StdSimplex ℝ N`), the
randomized rule of a nomination rule (`NominationRule.toRandomized`), the randomized forms of
impartiality and negative unanimity (`RandomizedRule.IsImpartial`,
`RandomizedRule.IsNegativelyUnanimous`), the renaming of a profile by a permutation of the agents
(`NominationProfile.rename`), symmetry (`RandomizedRule.IsSymmetric`) and the symmetrization of a
randomized rule (`RandomizedRule.symmetrization`).

As in `MathlibExt.GameTheory.SocialChoice.ImpartialNomination`, the definitions apply to every
type of agents, finite where a score, the number of agents or a sum needs it; the source takes a
finite set of at least two.

## References

* R. Holzman and H. Moulin, *Impartial nominations for a prize*, Econometrica 81(1) (2013),
  173–196, https://doi.org/10.3982/ECTA10523; the published version was read. Section 4,
  pp. 188–189: Definition 4, the randomized axioms, the renaming, symmetry and the symmetrization.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ImpartialNomination

open Convexity Finset

variable {N : Type*}

/-- **Randomized nomination rules.** On a set $N$ of agents, a randomized rule $\varphi$ assigns
winning probabilities $\varphi_i(x)\ge 0$ to the agents $i\in N$ at each nomination profile $x$.
Only finitely many are nonzero and $\sum_{i\in N}\varphi_i(x)=1$.

Source: introduced here, for the randomized nomination rules of Holzman and Moulin (Econometrica
81 (2013) 173–196, https://doi.org/10.3982/ECTA10523, Definition 4, p. 188; the published version
(the version read)), which are stated there for a finite set of at least two agents. -/
abbrev RandomizedRule (N : Type*) : Type _ := NominationProfile N → StdSimplex ℝ N

/-- **The randomized nomination rule of a nomination rule.** At each profile $x$, the randomized
rule associated with a nomination rule $\phi$ puts probability $1$ on the winner $\phi(x)$.

Source: introduced here, for the identification of a nomination rule with a randomized one by
Holzman and Moulin (Econometrica 81 (2013) 173–196, https://doi.org/10.3982/ECTA10523, Section 4,
p. 188; the published version (the version read)), which is stated there as the deterministic award
of the prize identified with the degenerate lottery concentrated on the winner. -/
noncomputable def NominationRule.toRandomized (φ : NominationRule N) : RandomizedRule N :=
  fun x => StdSimplex.single (φ x)

namespace RandomizedRule

/-- **Impartial randomized nomination rules.** A randomized rule $\varphi$ is impartial if, for
every profile $x$, agent $i$ and nominee $y\ne i$, changing only the ballot of $i$ to $y$ gives
a profile $x'$ with the same winning probability for $i$: $\varphi_i(x')=\varphi_i(x)$.

Source: introduced here, for the impartiality of randomized nomination rules of Holzman and Moulin
(Econometrica 81 (2013) 173–196, https://doi.org/10.3982/ECTA10523, Section 4, p. 188; the
published version (the version read)), which is stated there for a finite set of at least two
agents. -/
def IsImpartial [DecidableEq N] (φ : RandomizedRule N) : Prop :=
  ∀ (x : NominationProfile N) (i y : N) (h : y ≠ i),
    (φ (x.update i y h)).weights i = (φ x).weights i

/-- **Negatively unanimous randomized nomination rules.** On a finite set of agents, a randomized
rule $\varphi$ is negatively unanimous if, at every profile $x$, each agent $i$ with no
nominations has winning probability $\varphi_i(x)=0$.

Source: introduced here, for the negative unanimity of randomized nomination rules of Holzman and
Moulin (Econometrica 81 (2013) 173–196, https://doi.org/10.3982/ECTA10523, Section 4, p. 188; the
published version (the version read)), which is stated there for a finite set of at least two
agents. -/
def IsNegativelyUnanimous [Fintype N] [DecidableEq N] (φ : RandomizedRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = 0 → (φ x).weights i = 0

end RandomizedRule

namespace NominationProfile

/-- **Renaming a nomination profile.** For a permutation $\sigma$ of the agents and a profile $x$,
the renamed profile $x^\sigma$ satisfies $(x^\sigma)_k=\sigma(x_{\sigma^{-1}(k)})$ for each
agent $k$.

Source: introduced here, for the renaming of nomination profiles of Holzman and Moulin (Econometrica
81 (2013) 173–196, https://doi.org/10.3982/ECTA10523, Section 4, p. 188; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def rename (σ : Equiv.Perm N) (x : NominationProfile N) : NominationProfile N :=
  ⟨fun k => σ (x.1 (σ.symm k)), fun k h => x.2 (σ.symm k) ((Equiv.eq_symm_apply σ).2 h)⟩

-- The nomination of `σ i` in `x^σ` is `σ (x i)`.
@[simp] theorem rename_apply (σ : Equiv.Perm N) (x : NominationProfile N) (i : N) :
    (x.rename σ).1 (σ i) = σ (x.1 i) := by
  simp [rename]

-- Renaming by the identity changes nothing.
@[simp] theorem rename_one (x : NominationProfile N) : x.rename 1 = x :=
  rfl

-- Renaming by `σ * τ` renames by `τ`, then by `σ`.
theorem rename_mul (σ τ : Equiv.Perm N) (x : NominationProfile N) :
    x.rename (σ * τ) = (x.rename τ).rename σ :=
  rfl

end NominationProfile

namespace RandomizedRule

/-- **Symmetric randomized nomination rules.** A randomized rule $\varphi$ is symmetric if, for
every permutation $\sigma$ of the agents, profile $x$ and agent $i$, renaming $x$ by $\sigma$
to obtain $x^\sigma$ preserves the corresponding weight:
$\varphi_{\sigma(i)}(x^\sigma)=\varphi_i(x)$.

Source: introduced here, for the symmetry of randomized nomination rules of Holzman and Moulin
(Econometrica 81 (2013) 173–196, https://doi.org/10.3982/ECTA10523, Section 4, p. 188; the
published version (the version read)), which is stated there for a finite set of at least two
agents. -/
def IsSymmetric (φ : RandomizedRule N) : Prop :=
  ∀ (σ : Equiv.Perm N) (x : NominationProfile N) (i : N),
    (φ (x.rename σ)).weights (σ i) = (φ x).weights i

/-- **Symmetrization of a randomized nomination rule.** For a randomized rule $\varphi$ on a
finite set of $n$ agents, let $S$ be the set of their permutations. At profile $x$, agent $i$
has winning probability $\frac{1}{n!}\sum_{\sigma\in S}\varphi_{\sigma(i)}(x^\sigma)$ under the
symmetrized rule, where $x^\sigma$ is the profile renamed by $\sigma$.

Source: introduced here, for the symmetrization of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 4, p. 189; the published version (the version
read)), which is stated there for a finite set of at least two agents. -/
noncomputable def symmetrization [Fintype N] [DecidableEq N] (φ : RandomizedRule N) :
    RandomizedRule N := fun x =>
  { weights := Finsupp.equivFunOnFinite.symm fun i =>
      ((Fintype.card N).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm N, (φ (x.rename σ)).weights (σ i)
    nonneg := fun i => by
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
      positivity
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ σ : Equiv.Perm N, ∑ i, (φ (x.rename σ)).weights (σ i) = 1 := fun σ => by
        rw [Equiv.sum_comp σ fun i => (φ (x.rename σ)).weights i]
        exact StdSimplex.total_of_fintype _
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity) }

-- The weights of the symmetrization.
@[simp] theorem symmetrization_weights [Fintype N] [DecidableEq N] (φ : RandomizedRule N)
    (x : NominationProfile N) (i : N) :
    (symmetrization φ x).weights i =
      ((Fintype.card N).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm N, (φ (x.rename σ)).weights (σ i) :=
  rfl

end RandomizedRule

end MathlibExt.GameTheory.SocialChoice.ImpartialNomination
