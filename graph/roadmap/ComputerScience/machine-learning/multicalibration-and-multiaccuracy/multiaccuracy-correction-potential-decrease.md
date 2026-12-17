# Each multiaccuracy correction decreases the squared distance to the Bayes predictor

Let $D$ be a probability measure on $X \times \{0,1\}$, with the label $y$ read as $0$ or $1$, let $\kappa$ be a Markov kernel from $X$ to $\{0,1\}$ that disintegrates $D$ over its first marginal, and write $p^*(x)$ for the [probability that the label is $1$](../pac-learning/bayes-optimal-predictor/kernel-true-prob.md) under $\kappa(x)$, the Bayes predictor. Let $p, c : X \to \mathbb R$ be measurable with $p(x) \in [0,1]$ and $c(x) \in [-1,1]$ for every $x$ (indicators of subpopulations being the main example of $c$), let $\alpha \ge 0$, and write $\Pi$ for the projection of $\mathbb R$ onto $[0,1]$. Then:

1. if $\alpha \le \mathbb E\bigl[c(x)(y - p(x))\bigr]$, then

    $$\mathbb E\Bigl[\bigl(\Pi(p(x) + \alpha c(x)) - p^*(x)\bigr)^2\Bigr] \le \mathbb E\bigl[(p(x) - p^*(x))^2\bigr] - \alpha^2;$$

2. for every $v \in \mathbb R$, if $\alpha \le \mathbb E\bigl[c(x)(y - v)\,\mathbf 1[p(x) = v]\bigr]$, then the predictor $p'$ equal to $\Pi(p(x) + \alpha c(x))$ where $p(x) = v$ and to $p(x)$ elsewhere satisfies

    $$\mathbb E\bigl[(p'(x) - p^*(x))^2\bigr] \le \mathbb E\bigl[(p(x) - p^*(x))^2\bigr] - \alpha^2 .$$

## Sources

- U. Hebert-Johnson, M. P. Kim, O. Reingold, G. N. Rothblum, "Multicalibration: Calibration for the (Computationally-Identifiable) Masses", ICML (2018), arXiv:1711.08513v2, the proofs of Lemma 3.2 and Lemma 3.6, which bound below the decrease of $\lVert p^* - x \rVert^2$ under the projected update for a finite universe of $N$ individuals sampled uniformly, with Bernoulli outcomes and steps computed from statistical queries (Lemma 3.2) or guess-and-check queries (Lemma 3.6). The statement above, for any probability measure $D$ with a disintegrating kernel, any $c$ with values in $[-1, 1]$, the step $\alpha$ under the two stated hypotheses and the decrease $\alpha^2$, is derived here.
- M. P. Kim, A. Ghorbani, J. Zou, "Multiaccuracy: Black-Box Post-Processing for Fairness in Classification", AIES (2019), arXiv:1805.12317.
