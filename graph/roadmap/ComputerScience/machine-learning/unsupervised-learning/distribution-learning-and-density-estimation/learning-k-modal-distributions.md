# Learning k-modal distributions via testing

Daskalakis, Diakonikolas and Servedio showed that a k-modal distribution over n points can be learned to total variation error epsilon with about k log n over epsilon cubed samples, nearly optimal, by using monotonicity testers to locate the modes.

**Theorem (Daskalakis–Diakonikolas–Servedio, 2014).** A distribution $p$ on $[n] = \{1, \ldots, n\}$ is $k$-modal if its probability mass function changes between nondecreasing and nonincreasing at most $k$ times. Let $n \ge 2$, $1 \le k \le n$, and $\varepsilon, \delta \in (0, 1)$. There is an algorithm that, given i.i.d. samples from an unknown $k$-modal distribution $p$ on $[n]$, outputs with probability at least $1 - \delta$ (a succinct description of) a hypothesis distribution $h$ on $[n]$ with $d_{\mathrm{TV}}(p, h) \le \varepsilon$, using

$$
\left(\frac{k\log(2n/k)}{\varepsilon^3} + \frac{k^2}{\varepsilon^3}\log\Bigl(2 + \frac{k}{\varepsilon}\Bigr)\log\log\Bigl(4 + \frac{k}{\varepsilon}\Bigr)\right)\cdot\tilde O\Bigl(\log\frac2\delta\Bigr)
$$

samples and $\mathrm{poly}(k, \log n, 1/\varepsilon, \log(1/\delta))$ bit operations; the guards $2n/k$, $2 + k/\varepsilon$, $4 + k/\varepsilon$ and $2/\delta$ only keep the logarithms positive, and $\tilde O$ hides factors polylogarithmic in its argument. Conversely (Proposition 1.2, stated in the source for $\varepsilon \ge n^{-\Omega(1)}$), there are absolute constants $c, c_0 \in (0, 1/4)$ and $C_0$ such that for $n \ge C_0$, $1 \le k \le n^{c}$ and $n^{-c} \le \varepsilon \le c_0$, every algorithm learning $k$-modal distributions on $[n]$ to total variation distance $\varepsilon$ with success probability $2/3$ needs $\Omega(k\log(n/k)/\varepsilon^3)$ samples. Both restrictions are needed. The error must be bounded away from $1$: at $\varepsilon = 1 - 1/n$, the uniform distribution, output without any sample, is within $\varepsilon$ of every distribution on $[n]$. And $k$ and $\varepsilon$ must keep the bound below the generic $O(n/\varepsilon^2)$ learner for arbitrary distributions on $[n]$: with $k \le n^{c}$ and $\varepsilon \ge n^{-c}$, $k\log(n/k)/\varepsilon^3 \le n^{3c}\log n\,/\varepsilon^2 = o(n/\varepsilon^2)$, whereas for $k = \lfloor n/2\rfloor$ and $\varepsilon = n^{-c}$ the displayed formula would exceed the generic upper bound by a polynomial factor.

## Expansion

Birgé's algorithm learns a monotone distribution on $[n]$ with $O(\log(n)/\varepsilon^3)$ samples by partitioning $[n]$ into $O(\log(n)/\varepsilon)$ intervals of geometrically increasing length and outputting the flattened empirical distribution. For $k$-modal distributions the algorithm partitions $[n]$ into $O(k/\varepsilon)$ intervals of roughly equal mass and uses a monotonicity tester on each, with sample-efficient testing via the flattening trick, to find a decomposition into $O(k)$ intervals on which $p$ is close to monotone, plus a few light intervals; it then runs Birgé's algorithm on each monotone piece. The lower bound embeds $k$ independent instances of the monotone lower bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Birgé's oblivious decomposition and learner for monotone distributions.
- Testing monotonicity of distributions with few samples.
- Assouad-type lower bounds for monotone and $k$-modal distributions.

## Depends on

- [High-probability sample complexity of learning a discrete distribution](../../generalization-bounds-and-concentration/learning-a-discrete-distribution-in-total-variat/remaining-clauses-of-learning-a-discrete-distribution-in-tot.md)

## Proof depends on

- [High-probability sample complexity of learning a discrete distribution](../../generalization-bounds-and-concentration/learning-a-discrete-distribution-in-total-variat/remaining-clauses-of-learning-a-discrete-distribution-in-tot.md)

## Sources

- C. Daskalakis, I. Diakonikolas and R. A. Servedio, "Learning k-modal distributions via testing", Theory of Computing 10 (2014), Article 20, [doi:10.4086/toc.2014.v010a020](https://doi.org/10.4086/toc.2014.v010a020) (Theorem 1.1 for the upper bound with the $\tilde O(\log(1/\delta))$ confidence factor; Proposition 1.2 for the lower bound in the range $\varepsilon \ge 1/n^{\Omega(1)}$).
