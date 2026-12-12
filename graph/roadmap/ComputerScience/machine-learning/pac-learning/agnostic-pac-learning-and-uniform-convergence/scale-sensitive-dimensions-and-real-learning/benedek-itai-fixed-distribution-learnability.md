# Benedek-Itai: learnability under a fixed distribution iff finite covering numbers

When the example distribution is fixed and known, a concept class is PAC learnable exactly when it is totally bounded in the disagreement pseudometric, and the logarithm of the covering number governs the sample size.

Let $(X, \mathcal{B}, P)$ be a probability space and $C \subseteq \mathcal{B}$ a concept class with pseudometric $d_P(c, c') = P(c \,\triangle\, c')$. Let $N(\varepsilon)$ be the minimal number of $d_P$-balls of radius $\varepsilon$ (centers in $\mathcal{B}$) covering $C$, and $M(\varepsilon) = \sup\{|F| : F \subseteq C,\ d_P(c, c') > \varepsilon \text{ for distinct } c, c' \in F\}$ the strict packing number. Learning under $P$ means: for all $\varepsilon, \delta \in (0,1)$, from $m(\varepsilon, \delta)$ examples $(x_i, c(x_i))$, $x_i$ i.i.d. $P$, and any target $c \in C$, output a measurable $h$ with $d_P(h, c) \le \varepsilon$ with probability at least $1 - \delta$.

**Theorem (Benedek-Itai).** $C$ is learnable under $P$ if and only if $N(\varepsilon) < \infty$ for every $\varepsilon > 0$. The learner that fixes an $\varepsilon/2$-cover $\{c_1, \dots, c_N\}$ and outputs a cover element with the fewest disagreements succeeds with

$$
m(\varepsilon, \delta) = O\Big( \frac{1}{\varepsilon}\log\frac{N(\varepsilon/2)}{\delta} \Big),
$$

and every learner under $P$ needs at least $\log_2\big((1 - \delta)M(2\varepsilon)\big)$ examples.

## Expansion

Sufficiency: one cover element is within $\varepsilon/2$ of the target, and a multiplicative Chernoff bound comparing each candidate's empirical disagreement rate with the threshold $3\varepsilon/4$, together with a union bound over $N$ candidates, shows that a minimum-disagreement candidate has error at most $\varepsilon$; the multiplicative form is what gives the $1/\varepsilon$ rather than $1/\varepsilon^2$ scale. Necessity: conditional on the $m$ sample points, the learner sees one of at most $2^m$ binary label transcripts, each leading to an output within $\varepsilon$ of at most one member of a strictly $2\varepsilon$-separated family; averaging over the family bounds the success probability by $2^m/M(2\varepsilon)$. A good expansion adds pages for covering versus strict packing in a pseudometric space and the transcript-counting lower bound.

## Depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Every nonempty finite class is PAC learnable](../../occam-bound-for-consistent-learners/is-paclearnable-of-finite.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Sources

- Gyora M. Benedek, Alon Itai, *Learnability with respect to fixed distributions*, Theoretical Computer Science 86(2) (1991), Theorems 1-3 (sufficiency via finite covers and the packing lower bound). <https://doi.org/10.1016/0304-3975(91)90026-x>
