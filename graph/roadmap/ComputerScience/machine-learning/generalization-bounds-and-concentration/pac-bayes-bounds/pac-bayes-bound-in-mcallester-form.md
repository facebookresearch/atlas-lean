# PAC-Bayes bound (McAllester form)

Let $H$ and $Z$ be measurable spaces, let $\ell:H\times Z\to[0,1]$ be a jointly measurable loss, let $D$ be a probability measure on $Z$, let $P$ be a probability measure on $H$, the prior, chosen before the sample, let $m\ge2$ be an integer and let $\delta\in(0,1)$. For a posterior $Q$, a probability measure on $H$, let $L_D(Q)$ and $L_S(Q)$ be its [generalization and training losses](loss-of-a-posterior.md), and let $D(Q\Vert P)\in[0,\infty]$ be the [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) of $Q$ with respect to $P$. Then, with probability at least $1-\delta$ over an i.i.d. sample $S=(z_1,\ldots,z_m)$ from $D$, every posterior $Q$, including one that depends on $S$, satisfies

$$L_D(Q)\le L_S(Q)+\sqrt{\frac{D(Q\Vert P)+\ln(m/\delta)}{2(m-1)}}.$$

Here "with probability at least $1-\delta$" means that the set of samples $S$ for which some posterior violates the inequality has outer probability at most $\delta$. When $D(Q\Vert P)=\infty$ the right side is $+\infty$ and the inequality holds trivially.

## Depends on

- [Expected and empirical loss of a posterior](loss-of-a-posterior.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Sub-Gaussian empirical-mean deviation and its square exponential moment](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/subgaussian-empirical-mean-deviation.md): with $f = \ell(h, \cdot)$ it bounds $\mathbb E_S\, e^{2(m-1)(L_D(h)-L_S(h))^2}$ by $\sqrt m \le m$ for each $h$
- [Donsker–Varadhan inequality for bounded test functions](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integral-sub-log-integral-exp-le-to-real.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): for $(\mathbb E_{h\sim Q}\Delta(h))^2\le\mathbb E_{h\sim Q}\Delta(h)^2$, where $\Delta(h)=L_D(h)-L_S(h)$
- [Joint measurability of the exponentiated generalisation gap](measurable-of-real-exp-gap.md): the same measurability, of $(S, h) \mapsto e^{2(m-1)\Delta(h)^2}$, is needed for the exchange of the expectations

## Related topics

- [Catoni's PAC-Bayes bound](catoni-pac-bayes.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press (2014), <https://doi.org/10.1017/CBO9781107298019>; read in the authors' copy <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>, printed page numbers, §31.1, Theorem 31.1 and its proof, pp. 416–417: Markov's inequality (31.1), the change of measure (31.2) by Jensen's inequality, the exchange of the expectations over $S$ and over the prior (31.4), the bound $\mathbb E_S[e^{2(m-1)\Delta(h)^2}]\le m$, and Jensen's inequality $(\mathbb E_{h\sim Q}\Delta(h))^2\le\mathbb E_{h\sim Q}\Delta(h)^2$ in (31.6).
