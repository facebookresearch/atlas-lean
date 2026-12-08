# The Bayes optimal mechanism attains monopoly profit asymptotically

In the setting of [the Bayes optimal mechanism](the-bayes-optimal-ex-post-mechanism-maximizes-virtual-surplus.md) with valuations drawn independently from an unknown $F$ and purchases of $0$ or $1/n$ units, suppose that as $n \to \infty$, $\hat F(v_i \mid v_{-i}) \to F(v_i)$ and $\hat f(v_i \mid v_{-i}) \to f(v_i)$ in probability for each $v_i$, and $m_i(v)$ is asymptotically uniformly integrable: for each $v_i$,

$$
\lim_{M \to \infty}\limsup_{n \to \infty}\mathbb{E}_{v_{-i} \mid F}\big[|m_i(v)|\,\mathbf 1\{|m_i(v)| > M\}\big] = 0
$$

(for instance, $\mathbb{E}_{v_{-i} \mid F}[m_i(v)^2]$ is bounded uniformly in $n$ for each $v_i$); suppose also conditions (i)–(iii) of that result and that $C : [0, 1] \to \mathbb{R}$ is continuous. Then the expected profit of that mechanism converges to the maximum profit $\pi^*$ attainable asymptotically with $F$ known.

## Depends on

- [The Bayes optimal ex post mechanism maximizes virtual surplus](the-bayes-optimal-ex-post-mechanism-maximizes-virtual-surplus.md)

## Proof depends on

- [Posted pricing is asymptotically optimal with known demand](posted-pricing-is-asymptotically-optimal-with-known-demand.md)
- [Uniform integrability equivalences](../../../../MeasureTheory/integration/scheff-s-lemma/uniform-integrable-tfae-of-tendsto-in-me.md)

## Expansion

The source's proof uses the asymptotic optimality of posted pricing with known demand, whose separation hypotheses it takes as implied, and bounds the loss from not knowing $F$ by twice $\mathbb{E}_{v \mid F}|m_i(v) - m_F(v_i)|$ with $m_F$ the true virtual valuation; consistency gives pointwise convergence in probability, uniform integrability and Theorem 2.20 of van der Vaart (1998) give convergence of the conditional expectations, and dominated convergence concludes. A good expansion states which hypotheses of the known-demand result are assumed, proves the bound on the loss for the $1/n$-unit model, and carries out the limit argument with the uniform integrability theorem as an external prerequisite.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section IV, Proposition 7 and footnote 25 (p. 521), and Appendix, proof of Proposition 7 (pp. 527–528).
