
# Stationary wealth has a fat tail

In the [income fluctuation problem with capital income risk](income-fluctuation-problem-with-capital-income-risk.md), under (A1)–(A4):

1. the problem has a unique optimal consumption function $c$, which is continuous, increasing and concave, with $c(a)/a \to 1 - \mu$ as $a \to \infty$;
2. the wealth accumulation equation under $c$ has a unique stationary distribution;
3. for every $\varepsilon \in (0, \mu)$ there are $\mu_\varepsilon \in (\mu - \varepsilon, \mu]$, $\alpha_\varepsilon > 1$ with $\mathbb E[(\mu_\varepsilon R)^{\alpha_\varepsilon}] = 1$, and $C_\varepsilon > 0$, such that a random variable $a$ with the stationary distribution satisfies

    $$\liminf_{x \to \infty} x^{\alpha_\varepsilon}\, \mathbb P(a > x) \ge C_\varepsilon.$$

So stationary wealth has a power-law lower bound on its upper tail.

## Depends on

- [Income fluctuation problem with capital income risk](income-fluctuation-problem-with-capital-income-risk.md)
- [The tail exponent of the linear bound exceeds one](the-tail-exponent-of-the-linear-bound-exceeds-one.md)

## Proof depends on

- [The geometric ergodic theorem](../../../../Probability/markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/the-geometric-ergodic-theorem.md): a proof prerequisite, for item 2.
- [Maximal irreducibility measures exist](../../../../Probability/markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/maximal-irreducibility-measures-exist.md): a proof prerequisite, for item 2.

- [Asymptotically linear random recursions have Pareto tails](../../../../Probability/markov-chains/autoregressive-processes/heavy-tails-of-iterated-random-lipschitz-maps/asymptotically-linear-random-recursions-have-pareto-tails.md): a proof prerequisite, for item 3.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- item 1 is proved: existence and uniqueness of the optimal consumption function as the limit of finite-horizon solutions, its continuity, monotonicity and concavity, and its asymptotic slope $1 - \mu$ (the source's Theorems 1–2 and Propositions 2–5) (proof obligation);
- item 2 is proved, as in the source's Lemmas 6–8: $\varphi$-irreducibility with $\varphi$ given by the density of earnings, hence [$\psi$-irreducibility](../../../../Probability/markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/maximal-irreducibility-measures-exist.md); aperiodicity through a small set at the reflecting barrier $\underline y$; and a drift condition toward a petite set, so that [the geometric ergodic theorem](../../../../Probability/markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/the-geometric-ergodic-theorem.md) gives an invariant probability to which the transition probabilities converge from every point of the full absorbing set $S_V$, from which uniqueness of the stationary law is derived (proof obligation);
- item 3 is proved by comparison with the process $\tilde a_{t+1} = R_{t+1}\, l(\tilde a_t) + y_{t+1}$, where $l$ is the savings function capped at the line $\mu_\varepsilon a$, using [Mirek's theorem](../../../../Probability/markov-chains/autoregressive-processes/heavy-tails-of-iterated-random-lipschitz-maps/asymptotically-linear-random-recursions-have-pareto-tails.md) on asymptotically linear random recursions, after verifying its Assumptions 1.6 and 1.7 for the capped process as the source does (proof obligation);

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The wealth distribution in Bewley economies with capital income risk", *Journal of Economic Theory* 159:489–515, 2015, <https://doi.org/10.1016/j.jet.2015.07.013> (version read: the published article, from the Internet Archive capture of 16 September 2026 of the co-author's former link, <https://shenghaozhu.weebly.com/uploads/2/3/0/5/23050810/benhabibbisinzhu2015.pdf>): Section 3.3 (Theorem 2 and Propositions 3–5), Section 4 (Theorem 3, Proposition 6, Definition 1, Theorem 4 and the comparison process (5)–(6), p. 498), and Appendix A.
