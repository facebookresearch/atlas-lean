# Learning Poisson binomial distributions

Daskalakis, Diakonikolas and Servedio showed that Poisson binomial distributions, sums of independent non-identical Bernoulli variables, can be learned to total variation error epsilon from a number of samples independent of n.

**Theorem (Daskalakis–Diakonikolas–Servedio, 2015).** A Poisson binomial distribution of order $n \ge 1$ is the law of $X = \sum_{i=1}^n X_i$ for independent $X_i \sim \mathrm{Bernoulli}(p_i)$, $p_i \in [0, 1]$. There is an algorithm that, given $n$, $0 < \varepsilon, \delta < 1$ and i.i.d. samples from an unknown Poisson binomial distribution $X$ of order $n$, outputs with probability at least $1 - \delta$ a hypothesis distribution $\hat X$ on $\{0, \ldots, n\}$ with $d_{\mathrm{TV}}(X, \hat X) \le \varepsilon$, using $\tilde O(\varepsilon^{-3})\cdot\log(2/\delta)$ samples and running time $\tilde O\bigl(\log(n + 1)\,\varepsilon^{-3}\bigr)\cdot\log(2/\delta)$ (the confidence factor written as $\log(2/\delta)$, which is at least $\log 2$ and at least the source's $\log(1/\delta)$) in a bit model in which arithmetic on $O(\log(n+1))$-bit integers costs one step. The hypothesis is either a distribution supported on an interval of length $O(1/\varepsilon^3)$ given explicitly or a translated binomial distribution. For every $n \ge 1$ and every $\varepsilon \in (0, 1/8]$, any algorithm for this task with success probability $2/3$ needs $\Omega(1/\varepsilon^2)$ samples, already for Bernoulli distributions (order $1$), since distinguishing means $1/2$ and $1/2 + 4\varepsilon$ requires that many samples; for large $\varepsilon$ the task can be trivial, so the lower bound is stated only for small $\varepsilon$.

## Expansion

A structural theorem (Daskalakis–Papadimitriou) states that every Poisson binomial distribution is $\varepsilon$-close either to a sparse form, a distribution supported on an interval of length $O(1/\varepsilon^3)$ that is itself a Poisson binomial distribution with few nontrivial summands (hence unimodal, or more precisely log-concave), or to a heavy form, a translated binomial distribution with variance at least of order $1/\varepsilon^2$. The algorithm runs two learners in parallel: Birgé's algorithm for unimodal distributions on the short interval, which uses $\tilde O(1/\varepsilon^3)$ samples thanks to unimodality, and a learner estimating the mean and variance of a translated binomial approximation. A hypothesis-selection tournament (Scheffé-type) with $O(\log(1/\delta)/\varepsilon^2)$ additional samples picks a candidate within $O(\varepsilon)$ of the truth.

Key unstated prerequisites needed before this node is ready for formalization:

- The sparse-or-heavy structural theorem for Poisson binomial distributions.
- Birgé's sample-efficient learner for unimodal distributions.
- Scheffé-type hypothesis selection between candidate distributions.

## Depends on

- [High-probability sample complexity of learning a discrete distribution](../../generalization-bounds-and-concentration/learning-a-discrete-distribution-in-total-variat/remaining-clauses-of-learning-a-discrete-distribution-in-tot.md)

## Proof depends on

- [High-probability sample complexity of learning a discrete distribution](../../generalization-bounds-and-concentration/learning-a-discrete-distribution-in-total-variat/remaining-clauses-of-learning-a-discrete-distribution-in-tot.md)

## Sources

- C. Daskalakis, I. Diakonikolas and R. A. Servedio, "Learning Poisson binomial distributions", Algorithmica 72(1) (2015), 316–357, [doi:10.1007/s00453-015-9971-3](https://doi.org/10.1007/s00453-015-9971-3) (main learning theorem and the lower bound).
