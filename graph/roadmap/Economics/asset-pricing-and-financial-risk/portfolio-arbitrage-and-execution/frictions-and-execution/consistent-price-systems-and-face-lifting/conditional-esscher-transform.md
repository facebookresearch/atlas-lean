# Conditional Esscher transform with small second moment

Let $\mathcal G \subseteq \mathcal H$ be σ-algebras on a probability space $(\Omega, \mathcal F, P)$, let $A \in \mathcal G$, let $X$ be a bounded $\mathcal H$-measurable $\mathbb R^d$-valued random variable and let $\eta > 0$ be $\mathcal G$-measurable, such that:

1. $X = 0$ on $A$;
2. for almost every $\omega \in \Omega \setminus A$, $0$ lies in the interior of the convex hull of the support of a [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of $X$ given $\mathcal G$ at $\omega$;
3. $P(X = 0 \mid \mathcal G) > 0$ almost surely.

Then there is an $\mathcal H$-measurable random variable $Z > 0$ with $E[Z] < \infty$ such that, almost surely, $E[Z \mid \mathcal G] = 1$, $E[Z X \mid \mathcal G] = 0$, $E[Z |X|^2 \mid \mathcal G] \le \eta$ and $E[Z 1_{\{X \ne 0\}} \mid \mathcal G] \le \eta$.

## Depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Convergent random subsequences](../../utility-maximization/one-step-and-dynamic-programming-lemmas/convergent-random-subsequences.md)

## Proof route

The proof minimizes the conditional Laplace transform $\varphi(\theta, \omega) = \int e^{\theta \cdot x} \mu(\omega, dx)$, which tends to infinity as $|\theta| \to \infty$, takes $Z' = e^{\theta^* \cdot X} / E[e^{\theta^* \cdot X} \mid \mathcal G]$ at the minimizer $\theta^*$, and rescales the weight of $\{X = 0\}$ to obtain the last two bounds. It uses the coercivity bound $\operatorname{ess\,inf}_v P(v \cdot X > \delta/2 \mid \mathcal G) > 0$ over $\mathcal G$-measurable unit vectors $v$, through a $\mathcal G$-measurable random subsequence along which such vectors converge (Kabanov and Stricker, "A teachers' note on no-arbitrage criteria" (2001), Lemma 2; see also Schachermayer (1992), Lemma 2.6); and a measurable choice of the minimizer $\theta^*$.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 3, Lemma 3.1 and its proof.
