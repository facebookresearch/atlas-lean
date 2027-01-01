# Unbiased estimates of loss differences from signals

Fix neighbours $a,b$ in a finite partial-monitoring game. Let $p$ be a probability vector on $[k]$ with $p_c>0$ for every action $c$, and draw $A$ with law $p$. For any $f:[k]\times\Sigma\to\mathbb R$, the following conditions are equivalent:

- For each fixed outcome $i\in[d]$, the estimate $f(A,\Phi_{Ai})/p_A$ has expectation $L_{ai}-L_{bi}$.
- For every $i\in[d]$ one has

    $$
    \sum_{c=1}^k f(c,\Phi_{ci})=L_{ai}-L_{bi}.
    $$

Such an $f$ exists exactly when the pair is globally observable. Such an $f$ with $f(c,\sigma)=0$ for all $c\notin N_{ab}$ and all $\sigma\in\Sigma$ exists exactly when the pair is locally observable. The support restriction is on $f$, not on $p$.

## Depends on

- [Minimax regret in a finite partial-monitoring game](partial-monitoring-minimax-regret.md)
- [Cells and neighbours in partial monitoring](partial-monitoring-cells-and-neighbours.md)
- [Signal matrices and observability in partial monitoring](partial-monitoring-observability.md)
- [Standard simplex](../../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Relative interior of the probability simplex](../../../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/simplex-interior.md)
- [Expectation under a probability mass function](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)

## Proof depends on

- [Expectation of a finitely supported distribution](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-eq-sum-of-finite-support.md)

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.2.2, p. 486, calculation leading to (37.3) and the global and local conditions below it; §37.4, pp. 489–490, equivalence following (37.6), and p. 492, all-action matrix in the proof sketch of Theorem 37.13.
- T. Lattimore and C. Szepesvári, [*Cleaning up the neighborhood: A full classification for adversarial partial monitoring*][lattimore2019cleaning], ALT 2019, PMLR 98, §2, PDF pp. 4–5, equation (2) and the importance-weighted estimate; Appendix C, PDF pp. 20–21, equation (17) and its matrix form.

[lattimore2019cleaning]: https://proceedings.mlr.press/v98/lattimore19a/lattimore19a.pdf
[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf
