# Prices estimated from others’ bids attain monopoly profit

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md) with valuations drawn independently from a distribution $F$ unknown to the seller, with a finite mean, assumed here, and cost $C(X) = cX$, let $\hat F(\cdot \mid v_{-i})$ be an estimator of $F$ from the others' valuations such that, as $n \to \infty$, $\sup_{v} |\hat F(v \mid v_{-i}) - F(v)| \to 0$ in probability, assumed here, and $v_i(1 - \hat F(v_i \mid v_{-i})) \to 0$ in probability as $v_i, n \to \infty$. Then the expected per-buyer profit of the pricing mechanism that offers buyer $i$ a price maximizing $(p - c)(1 - \hat F(p \mid v_{-i}))$ converges to the maximum expected per-buyer profit $\pi^*$ with $F$ known. The empirical distribution of the others' valuations satisfies the first condition, by the Glivenko–Cantelli theorem.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)
- [With constant marginal cost a posted price is optimal, general support](posted-price-optimality-with-general-support.md)

## Proof depends on

- [Glivenko–Cantelli theorem](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)

## Expansion

The source's proof bounds the loss on a buyer by twice $\sup_p |\pi(p) - \pi_i(p \mid v_{-i})|$, splits that supremum at a level $M$ into $M \sup_p |\hat F(p \mid v_{-i}) - F(p)|$ and the two tails $\sup_{p \ge M} p(1 - \hat F)$ and $\sup_{p \ge M} p(1 - F)$, and uses an extension of Lemma 2.11 of van der Vaart (1998) for the first term. A good expansion controls the tails, including the assumption $\mathbb{E}[v \mid F] < \infty$ that the proof uses when $\bar v = \infty$, and concludes by bounded convergence.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section IV, Proposition 6, footnotes 22–24, the remarks after Proposition 7, equations (10)–(11), and Appendix, proof of Proposition 6 (pp. 520–521, 527).
