
# Multipliers on the resource constraint characterize planning solutions

In the [planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md), fix a multiplier $\mu(z^t) \ge 0$ for the resource constraint in each aggregate history $z^t$. Let $G_t(L, x, z^t)$ be the social value of an existing firm with employment $L$, idiosyncratic productivity $x$ and aggregate history $z^t$, given by the recursion

$$G_t(L, x, z^t) = \sup \Bigl\{ x z_t F(L) - b L - \mu(z^t) \bigl[ L + \lambda(m) V \bigr] - C(V, L, x z_t) - f + \beta (1 - \delta) \sum_{x^+ \in X} \sum_{z_{t+1} \in Z} \pi(x^+ \mid x)\, \psi(z_{t+1} \mid z_t)\, G_{t+1}\bigl( (1 - s) L + m V,\ x^+,\ z^{t+1} \bigr) \Bigr\},$$

where the supremum is over $\delta \in [\delta_0, 1]$, $s \in [s_0, 1]$, $V \ge 0$ and $m \in [0, 1)$. Then:

1. if an allocation solves the planning problem with multipliers $\mu$, each firm's policies solve the recursion, and *complementary slackness* holds in every history: $\sum_{x \in X} \pi_0(x)\, G_t(0, x, z^t) \le K(z_t)$, with equality whenever $N_0(z^t) > 0$;
2. conversely, if each firm's policies in an allocation solve the recursion, complementary slackness holds and the resource constraint holds in every history, then the allocation solves the planning problem.

## Depends on

- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md)

## Proof depends on

The proof is not yet broken down into graph pages: the source proves part 1 by writing each firm's sequential problem as the recursion and part 2 by a chain of inequalities over discounted sums; the prerequisites both parts need are listed under Expansion.

## Expansion

This page becomes ready once:

- the sense in which an allocation "solves the planning problem with multipliers $\mu$" is made precise, through the Lagrangian that the source maximizes in its proof, with the conditions on $\mu$ under which the discounted sums over histories converge (statement prerequisite);
- the existence of value functions $G_t$ solving the recursion for given multipliers is stated, as a contraction on sequences of bounded functions on $[0, \bar L] \times X \times Z^{t+1}$ in the manner of [the firm social-value equation's unique bounded solution](firm-social-value-equation-has-a-unique-bounded-solution.md) (statement prerequisite; the source's Lemma A.4(a));
- the equivalence of each firm's sequential problem with the recursion (the principle of optimality) is established (proof obligation, part 1);
- the inequality chain of the source's proof of the converse is written with the summability that lets it add and rearrange discounted sums over histories (proof obligation, part 2).

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): Appendix A, equation (56), Lemma A.4(b) with complementary-slackness condition (57), and its proof.
