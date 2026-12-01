
# Positive-entry solutions of the firm equations solve the planning problem

In the [planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md), let $(G, M)$ solve the [firm social-value equation and the entry condition](firm-social-value-equation.md), and let $A$ be the allocation in which every firm follows policies attaining the suprema in the firm social-value equation and, in every history, entrants absorb the unemployed job seekers that the resource constraint leaves. If entry is positive in every history, $N_0(z^t) > 0$ for all $z^t$, then $A$ solves the planning problem.

## Depends on

- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md)
- [Firm social-value equation](firm-social-value-equation.md)
- [Multipliers on the resource constraint characterize planning solutions](multipliers-characterize-planning-solutions.md)

## Proof depends on

The proof is not yet broken down into graph pages: the source identifies the history-dependent multipliers with $M$ and applies the converse direction of the multiplier characterization listed under Depends on; the remaining steps are listed under Expansion.

## Expansion

This page becomes ready once:

- [the multiplier characterization of planning solutions](multipliers-characterize-planning-solutions.md) is ready (statement prerequisite);
- the allocation $A$ is constructed: policies attaining the suprema exist, the bound $\bar L$ on next-period employment does not bind at them (the source takes $\bar L$ large enough), and the laws of motion with entry as the residual of the resource constraint define $A$ (statement prerequisite);
- the proof sets $\mu(z^t) = \mu_i$ when $z_t = z_i$, shows that $G$ then solves the history-dependent recursion of the multiplier characterization with $G_t(L, x, z^t) = G(L, x, i)$, and derives complementary slackness from the entry condition and positive entry, so that the converse direction of the multiplier characterization applies (proof obligation).

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): Section 2.3.1, Proposition 4(a), and its proof in Appendix A.
