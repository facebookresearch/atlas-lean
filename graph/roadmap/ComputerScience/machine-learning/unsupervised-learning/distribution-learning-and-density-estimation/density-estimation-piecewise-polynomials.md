# Efficient density estimation via piecewise polynomial approximation

Chan, Diakonikolas, Servedio and Sun gave a sample-optimal, nearly linear-time algorithm that learns any univariate distribution close to a piecewise polynomial density, in total variation distance.

**Theorem (Chan–Diakonikolas–Servedio–Sun, 2014).** For integers $t \ge 1$ and $d \ge 0$ let $\mathcal{P}_{t,d}$ be the class of probability densities on an interval $I \subseteq \mathbb{R}$ that are piecewise polynomial with at most $t$ pieces, each a polynomial of degree at most $d$. There is an algorithm that, given $t$, $d$, $0 < \varepsilon, \delta < 1$ and $n = O\bigl(\frac{t(d+1)}{\varepsilon^2}\log^2\frac1\varepsilon + \frac{\log(1/\delta)}{\varepsilon^2}\bigr)$ i.i.d. samples from an arbitrary distribution $p$ on $\mathbb{R}$, outputs with probability at least $1 - \delta$ a hypothesis density $h$ (nonnegative, integrating to $1$, itself piecewise polynomial with $O(t)$ pieces of degree at most $d$) with

$$
d_{\mathrm{TV}}(p, h) \le C\cdot\inf_{q \in \mathcal{P}_{t,d}}d_{\mathrm{TV}}(p, q) + \varepsilon
$$

for an absolute constant $C$, in time $\tilde O(n)\cdot\mathrm{poly}(d + 1)$ in the real-RAM model. Conversely, for all $t \ge 1$ and $d \ge 0$ with $t(d + 1) \ge 2$, every algorithm that learns $\mathcal{P}_{t,d}$ (on an unknown interval, or on $[0, 1]$ when $t(d+1) \ge 2$) to total variation error $\varepsilon$ with probability $2/3$ needs $\Omega(t(d+1)/\varepsilon^2)$ samples, for $\varepsilon$ below an absolute constant.

## Expansion

The algorithm uses the $\mathcal{A}_k$ distance, the maximum over unions of $k$ intervals of the difference in probability mass, with $k = O(t(d+1))$: by the VC inequality for unions of $k$ intervals, the empirical distribution is $\varepsilon$-close to $p$ in $\mathcal{A}_k$ distance with the stated number of samples. It then partitions the line into $O(t/\varepsilon)$ intervals of roughly equal empirical mass and merges them greedily, fitting on each candidate piece the degree-$d$ polynomial closest to the empirical distribution in $\mathcal{A}_{d+1}$ distance by an efficient linear-programming separation oracle; the output is normalized and made nonnegative. Because two piecewise polynomials with $t$ pieces of degree $d$ differ in sign at most $O(t(d+1))$ times, closeness in $\mathcal{A}_k$ distance to $p$ implies the total variation guarantee. The lower bound embeds $t(d+1)$ independent bit-encoding perturbations and applies Assouad's lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- The $\mathcal{A}_k$ distance and the VC inequality for unions of $k$ intervals.
- Projection onto degree-$d$ polynomials in $\mathcal{A}_{d+1}$ distance via linear programming.
- Assouad's lemma for the sample-complexity lower bound.

## Depends on

- [High-probability sample complexity of learning a discrete distribution](../../generalization-bounds-and-concentration/learning-a-discrete-distribution-in-total-variat/remaining-clauses-of-learning-a-discrete-distribution-in-tot.md)

## Proof depends on

- [High-probability sample complexity of learning a discrete distribution](../../generalization-bounds-and-concentration/learning-a-discrete-distribution-in-total-variat/remaining-clauses-of-learning-a-discrete-distribution-in-tot.md)

## Sources

- S.-O. Chan, I. Diakonikolas, R. A. Servedio and X. Sun, "Efficient density estimation via piecewise polynomial approximation", Proceedings of the 46th ACM Symposium on Theory of Computing (STOC 2014), 604–613, [doi:10.1145/2591796.2591848](https://doi.org/10.1145/2591796.2591848) (main algorithmic theorem and lower bound).
