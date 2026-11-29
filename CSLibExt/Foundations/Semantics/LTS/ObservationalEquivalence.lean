/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Observational equivalence by stratification

A labelled transition system encodes a family of observation relations: an $i$-experiment
from $p$ to $p'$ is a transition from $p$ to $p'$ labelled $i$. Use CSLib's
`bisimulationStep lts lts` for the one-step operator $E$. Its finite iterates from the
universal relation are the finite strata of `HomBisimilarityApprox`. Their intersection is
observational equivalence. CSLib's `LTS.ImageFinite` means that each state has finitely many
successors for each fixed label; this is not required for the construction.

## References

- Matthew Hennessy and Robin Milner, *Algebraic Laws for Nondeterminism and Concurrency*,
  Journal of the ACM 32(1), 1985, pp. 137–161, §2.1, p. 139.
  <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>
-/

public section

namespace Cslib.LTS

variable {State Label : Type*}

/-- **Observational equivalence by stratification.** In a labelled transition system $L$,
an $i$-experiment on $p$ is an $i$-labelled transition out of $p$. For a binary relation $S$
on states, $p\,E(S)\,q$ means that for each label $i$, every $i$-experiment on $p$ ending at
$p'$ has a matching $i$-experiment on $q$ ending at some $q'$ with $p'\,S\,q'$, and every
$i$-experiment on $q$ ending at $q'$ has a matching $i$-experiment on $p$ ending at some $p'$
with $p'\,S\,q'$. Write $\sim_0$ for the universal relation and $\sim_{n+1}$ for
$E(\sim_n)$. Then `L.ObservationallyEquivalent p q` holds when $p \sim_n q$ for every
$n \in \mathbb{N}$, that is, when $(p,q)$ belongs to the intersection of the finite iterates
$E^n(\top)$. Neither the state type nor the label type is required to be finite or nonempty.
No image-finiteness is assumed (image-finiteness would require finitely many $i$-successors for
each state and label $i$).

Source: Matthew Hennessy and Robin Milner, *Algebraic Laws for Nondeterminism and Concurrency*,
§2.1, p. 139. -/
def ObservationallyEquivalent (lts : LTS State Label) : State → State → Prop :=
  ⨅ n : ℕ, (bisimulationStep lts lts)^[n] ⊤

/-- **Membership in all finite bisimilarity strata.** Two states of a labelled transition
system are observationally equivalent if and only if they belong to CSLib's homogeneous
bisimilarity approximation at every natural-number depth (including zero). This holds
without any image-finiteness assumption. -/
theorem observationally_equivalent_iff_forall_approx {lts : LTS State Label} {p q : State} :
    lts.ObservationallyEquivalent p q ↔ ∀ n : ℕ, HomBisimilarityApprox lts n p q := by
  simp only [ObservationallyEquivalent, ← BisimilarityApprox.natCast_eq_iterate, iInf_apply,
    iInf_Prop_eq]

end Cslib.LTS
