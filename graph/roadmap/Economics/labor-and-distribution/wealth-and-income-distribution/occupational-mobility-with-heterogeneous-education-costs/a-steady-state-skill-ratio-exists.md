
# A steady-state skill ratio exists

In the [two-occupation economy with random education costs](two-occupation-economy-with-random-education-costs.md), a steady state exists.

## Depends on

- [Two-occupation economy with random education costs](two-occupation-economy-with-random-education-costs.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- a skill ratio $\lambda$ is a steady state if and only if $u(\lambda) \cap d(\lambda) \ne \emptyset$ (proof obligation);
- the correspondence

    $$\Psi(\lambda) = \{\lambda + \mu_1 - \mu_2 : \mu_1 \in u(\lambda),\ \mu_2 \in d(\lambda)\}$$

    maps $[0, 1]$ into itself, since $\mu_1 \le 1 - \lambda$ and $\mu_2 \le \lambda$, and has nonempty convex values and a closed graph, because $u$ and $d$ do (proof obligation);

- a fixed point of $\Psi$, which exists by Kakutani's theorem, is a steady state (proof obligation).

## Sources
- D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history dependence", *Journal of Economic Theory* 137(1):49–78, 2007, <https://doi.org/10.1016/j.jet.2006.03.015> (version read: the publisher's typeset accepted article, marked "article in press"): Section 2, the characterization of steady states by the flows $u$ and $d$, Proposition 1, and its proof in the Appendix.
