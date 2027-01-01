# Exact value of the prophet-secretary ratio

What is the exact value of the prophet-secretary ratio, the [gambler-to-prophet ratio](../../ComputerScience/online-algorithms/random-order-and-iid-prophet-inequalities/prophet-ratio-by-arrival-model.md) of the random-order arrival model?

An instance consists of a number $n \ge 1$ and independent nonnegative random variables $X_1, \dots, X_n$ with $0 < \mathbb{E}[\max_i X_i] < \infty$, whose distributions are known to the gambler in advance. The values arrive one at a time in a uniformly random order, chosen independently of the values. At each arrival the gambler sees which variable arrives and its value, and must accept or reject it irrevocably; at most one value is accepted. A stopping rule may depend on the distributions and on everything seen so far, and it receives the accepted value, or $0$ if it accepts none. The quantity sought is

$$
\alpha_{\mathrm{PS}} = \inf_{\text{instances}} \ \sup_{\tau} \ \frac{\mathbb{E}[X_\tau]}{\mathbb{E}[\max_i X_i]},
$$

where the supremum is over all stopping rules and the expectation in the numerator is over both the values and the arrival order.

## Depends on

- [Gambler-to-prophet ratios under different arrival models](../../ComputerScience/online-algorithms/random-order-and-iid-prophet-inequalities/prophet-ratio-by-arrival-model.md)

## What would settle it

An exact answer gives a value $\alpha$ and proves both directions: on every instance some stopping rule has ratio at least $\alpha - \varepsilon$ for every $\varepsilon > 0$, and for every $\varepsilon > 0$ some instance admits no stopping rule with ratio above $\alpha + \varepsilon$. The guarantee may come from rules that depend on the instance; a single rule that works for all instances is not required. On the lower side, [fixed thresholds per variable](../../ComputerScience/online-algorithms/random-order-and-iid-prophet-inequalities/random-order-nonadaptive-bound.md) give $1 - 1/e$ on every instance, and no such nonadaptive rule does better on all instances; [blind strategies](../../ComputerScience/online-algorithms/random-order-and-iid-prophet-inequalities/blind-strategies-prophet-secretary.md) give $0.669$. The bound $0.675$ on that page limits blind strategies only, not general stopping rules. [Step-dependent thresholds](../../ComputerScience/online-algorithms/random-order-and-iid-prophet-inequalities/prophet-secretary-one-minus-inverse-e.md) that use the distributions only through $\mathbb{E}[\max_i X_i]$ give $1 - (n/(n+1))^n$ on instances with $n$ values, which increases to $1 - 1/e$.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

In a preprint dated 17 October 2026, Feng, Jin, Wu and Xiang prove a guarantee of $0.6902$ for prophet secretary with a rule that knows only the number of variables and the mean of the maximum, not the distributions; they note that the earlier mean-only guarantee, $1 - 1/e$, fell well short of the guarantees known with full distribution information, and they do not determine the optimal ratio.

## Sources

- Yilong Feng, Yaonan Jin, Xiaowei Wu and Xinyue Xiang, *Mean-only Prophet Inequalities*, arXiv:2610.24711v1 (2026), abstract; §1 for the open question (not read; unverified). <https://arxiv.org/abs/2610.24711v1> The source is a preprint.
