# Pooling segments do not cross with a general outside option

In [the model with a general outside option](pooling-two-prospects-with-a-general-outside-option.md), let $\langle \sigma, S \rangle$ maximize the Sender's payoff, and let $s_1 \ne s_2$ be signals sent with positive probability such that $G$ is differentiable with positive derivative at $\mathbb{E}[v \mid s_1]$ and at $\mathbb{E}[v \mid s_2]$, and whose pooling segments, the convex hulls of their pooled payoffs, do not lie on one line. If the two pooling segments intersect, they intersect only at a common end point.

## Proof sketch

The argument of [the uniform case](pooling-segments-of-a-profit-maximizing-rule-do-not-cross.md) applies: exchanging mass $\varepsilon$ with mean equal to an interior intersection point between the two signals leaves each signal's probability and posterior payoffs, hence the Sender's payoff, unchanged, so the new rule also maximizes it; one of the new pools contains payoffs spanning two different lines, while its posterior is the original one, at which $G$ has positive derivative, contradicting [the collinearity of pooled prospects with a general outside option](pooled-prospects-lie-on-a-line-with-a-general-outside-option.md).

## Depends on

- [Pooling two prospects when the outside option has a general distribution](pooling-two-prospects-with-a-general-outside-option.md)

## Proof depends on

- [Pooled prospects lie on a line with a general outside option](pooled-prospects-lie-on-a-line-with-a-general-outside-option.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section V.B, Lemma 13, with its proof in Appendix D (the proof of Lemma 4 with Lemma 12 in place of Lemma 3). This page assumes a positive derivative of $G$ at the two posterior values, as the proof of Lemma 12 needs. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
