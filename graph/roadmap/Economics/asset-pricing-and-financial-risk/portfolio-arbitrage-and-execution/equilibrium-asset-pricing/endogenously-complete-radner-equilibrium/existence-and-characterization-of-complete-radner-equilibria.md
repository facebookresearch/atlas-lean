# Existence and characterization of complete Radner equilibria in a diffusion economy

In the [diffusion economy](diffusion-economy-and-pareto-weights.md) under (A1)–(A7), a complete Radner equilibrium exists. The set $\mathcal W$ is nonempty and contained in the interior of the simplex $\Sigma^M$; every complete Radner equilibrium has the form $((B(w), S(w)), C(w))$ for some $w \in \mathcal W$, and conversely $((B(w), S(w)), C(w))$ is a complete Radner equilibrium for every $w \in \mathcal W$.

## Depends on

- [Diffusion economy and Pareto weights](diffusion-economy-and-pareto-weights.md)

## Proof depends on

- [Complete Radner equilibria and Arrow–Debreu equilibria correspond](radner-and-arrow-debreu-equilibria-correspond.md)

## Proof route

Arrow–Debreu equilibria are exactly the Pareto allocations at weights $w \in \mathcal W$, with state price $\mathcal P(w)$ given by the aggregate marginal utility, and $\mathcal W$ is nonempty by criteria for the existence of Arrow–Debreu equilibria. The aggregate utilities satisfy the same conditions as the individual ones, because the classes of utility functions involved are convex cones closed under sup-convolution in $c$. By the correspondence between the two equilibrium notions, it remains to show that each market $(B(w), S(w))$ is complete; this is a backward martingale representation problem for $Q(w)$-martingales of the form $E_{Q(w)}[\psi \mid \mathcal F_t]$, solved under the analyticity in time and the full-rank Jacobian condition of (A1)–(A2).

## Sources

- D. Kramkov, "Existence of an endogenously complete equilibrium driven by a diffusion", *Finance and Stochastics* 19(1):1–22, 2015, <https://doi.org/10.1007/s00780-014-0250-y>, read from arXiv:1304.3516v2, whose arXiv comment states that it was made identical to the version accepted by the journal: Section 4, Theorem 4.1, here stated for the time-homogeneous intermediate-consumption case (A6)–(A7); Section 5, Theorem 5.1; Section 6, the proof of Theorem 4.1.
