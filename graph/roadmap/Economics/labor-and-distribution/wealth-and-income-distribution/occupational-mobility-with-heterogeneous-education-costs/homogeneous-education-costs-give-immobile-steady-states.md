
# Homogeneous education costs give immobile steady states

In the [two-occupation economy with random education costs](two-occupation-economy-with-random-education-costs.md), suppose every child has the same education cost $x^* > 0$, so $\underline x = \bar x = x^*$. Then:

1. if $C^s(\underline\lambda, x^*) > B(\underline\lambda)$, the unique steady state is $\lambda = 0$;
2. otherwise, the set of steady states contains a nondegenerate interval;
3. every steady state has zero mobility: the measure of households whose children change occupation is zero.

## Depends on

- [Two-occupation economy with random education costs](two-occupation-economy-with-random-education-costs.md)

## Proof depends on

- [A steady-state skill ratio exists](a-steady-state-skill-ratio-exists.md): a proof prerequisite, for the characterization of steady states by the flows.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- (A1) holds because $F(0) = 0$; a steady state with $\lambda > 0$ has $\lambda < \bar\lambda$, so $w^s(\lambda) > w^n(\lambda)$ and $x^n(\lambda, \lambda) < x^s(\lambda, \lambda)$, and $x^n \le x^* \le x^s$, since otherwise all or no households educate; upward mobility forces $x^* = x^n$, so every skilled household educates and there is no downward mobility; since the upward and downward flows of a steady state are equal, both are zero, which is item 3 (proof obligation);
- the steady states are then the $\lambda > 0$ with $C^n(\lambda, x^*) \ge B(\lambda) \ge C^s(\lambda, x^*)$, and $\lambda = 0$ when $C^n(0, x^*) \ge B(0)$ (proof obligation);
- $B$ is strictly decreasing and $C^s(\cdot, x^*)$ strictly increasing on $[\underline\lambda, \bar\lambda]$, and both are constant on $[0, \underline\lambda)$; under the condition of item 1 no positive skill ratio is a steady state; otherwise some $\tilde\lambda \in (0, \bar\lambda)$ has $B(\tilde\lambda) = C^s(\tilde\lambda, x^*) < C^n(\tilde\lambda, x^*)$, and every skill ratio in a left neighborhood of $\tilde\lambda$ is a steady state, by continuity of $C^n$ (proof obligation).

## Sources
- D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history dependence", *Journal of Economic Theory* 137(1):49–78, 2007, <https://doi.org/10.1016/j.jet.2006.03.015> (version read: the publisher's typeset accepted article, marked "article in press"): Section 3, Proposition 2 (a), the first sentence of (b), and (c), with (6), and the proof in the Appendix with (10)–(12). The source's statements on income and the skill premium in (b) and on dynamics in (d) are planned statements of this card.
