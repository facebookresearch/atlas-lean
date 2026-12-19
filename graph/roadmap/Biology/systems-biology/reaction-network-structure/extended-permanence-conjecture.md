# Extended Permanence Conjecture

Must every endotactic mass-action reaction network be permanent, including the source's time-varying-rate setting? Permanence means concentrations eventually stay uniformly away from zero and infinity within a fixed stoichiometric class. It concerns robustness of biochemical dynamics, not convergence to one equilibrium.

## What would settle it

For each finite endotactic network and each admissible κ-variable rate function, prove global existence and permanence on every positive stoichiometric class. Preserve the source's piecewise-differentiable rates bounded away from zero and infinity and its quantifier order: fix the system and class before obtaining the eventual compact region. Do not silently strengthen this to one region uniform over every possible rate function.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Craciun, Nazarov and Pantea state the Extended Permanence Conjecture (§4) and prove persistence and permanence for two species. Feliu (2026 preprint) lists it among open boundary conjectures for reaction networks and distinguishes it from the cases treated there.

This page records the cited research question and asserts no theorem or present-status certification.

## Depends on

- [Is Endotactic](../chemical-reaction-network-theory/persistence-of-mass-action-systems/strongly-endotactic-permanence/is-endotactic.md)
- [Permanent $\kappa$-variable mass-action system](../chemical-reaction-network-theory/persistence-of-mass-action-systems/permanent-kappa-variable-mass-action-system.md)

## Expansion

[Two-species endotactic permanence](two-species-endotactic-permanence.md) settles the two-species case with time-varying rates (§6.2, Theorem 6.4, p. 17). The planar proof uses [directional dominance of a source monomial](directional-dominance-of-a-source-monomial.md) to control the contributions from reactions whose sources lie off the essential support (§6.1, equations (6.4)–(6.5), p. 15). The remaining step is to prove global existence and eventual confinement in a compact subset of each positive stoichiometric class for a fixed endotactic system with arbitrarily many species.

## Sources

- Gheorghe Craciun, Fedor Nazarov and Casian Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, arXiv:1010.3050v2 (2011), Definitions 2.6, 2.9 and 2.10, and §4. <https://arxiv.org/abs/1010.3050v2>
- Elisenda Feliu, *Persistence of bounded trajectories in positively transverse reaction networks*, arXiv:2610.11679v1 (2026), §1. <https://arxiv.org/abs/2610.11679v1>
