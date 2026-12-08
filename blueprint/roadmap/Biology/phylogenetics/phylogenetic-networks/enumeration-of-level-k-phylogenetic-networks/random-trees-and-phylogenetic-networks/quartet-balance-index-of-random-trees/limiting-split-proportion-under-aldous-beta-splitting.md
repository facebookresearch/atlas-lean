# Limiting split proportion under Aldous's beta-splitting model

In Aldous's $\beta$-splitting model, the root of a random tree on $n$ leaves splits the leaves into subtrees of sizes $L_n$ and $n - L_n$, where

$$ \Pr(L_n = i) = \frac{1}{a_n(\beta)} \frac{\Gamma(\beta + i + 1)\,\Gamma(\beta + n - i + 1)}{\Gamma(i + 1)\,\Gamma(n - i + 1)}, \qquad 1 \le i \le n - 1, $$

with $a_n(\beta)$ the normalizing constant.

**Theorem.** For $-1 < \beta < \infty$, $L_n / n$ converges in distribution, as $n \to \infty$, to $\tau_\beta \sim \mathrm{Beta}(\beta + 1, \beta + 1)$, the law with density

$$ f(x) = \frac{\Gamma(2\beta + 2)}{\Gamma(\beta + 1)^2}\, x^{\beta} (1 - x)^{\beta}, \qquad 0 < x < 1. $$

## Sources

- David Aldous, "Probability distributions on cladograms", in *Random Discrete Structures*, IMA Volumes in Mathematics and its Applications 76, Springer (1996), 1–18: the beta-splitting law of $L_n$, and Lemma 3, the limit.
- Krzysztof Bartoszek, "Limit distribution of the quartet balance index for Aldous’s $(\beta \ge 0)$-model", Applicationes Mathematicae 47 (2020), 29–44, <https://doi.org/10.4064/am2385-6-2019>. Published version of arXiv:1803.02136, cited next; locators there refer to the arXiv version.
- Krzysztof Bartoszek, "Limit distribution of the quartet balance index for Aldous's $(\beta \ge 0)$-model", arXiv:1803.02136v3 (2019), Lemma 2.1, which restates Lemma 3 of D. Aldous, "Probability distributions on cladograms" (1996). <https://doi.org/10.48550/arXiv.1803.02136>
