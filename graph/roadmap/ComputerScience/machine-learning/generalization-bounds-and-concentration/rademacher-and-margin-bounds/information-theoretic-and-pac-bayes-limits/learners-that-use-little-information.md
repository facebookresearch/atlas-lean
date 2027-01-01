# Lower bounds for learners that use little information

Learners revealing $I$ bits about their sample generalize with tail of order $(I + 1)/(m\varepsilon^2)$, which cannot be improved to logarithmic confidence dependence, and proper consistent learners for thresholds must reveal about $\log\log N$ bits.

For a learning algorithm $\mathcal{A}$ mapping samples $S$ of size $m$ to hypotheses $h : X \to \{0,1\}$, let $I = I(S; \mathcal{A}(S))$ (in bits) for $S \sim D^m$, and let $\operatorname{err}_D(h)$ and $\operatorname{err}_S(h)$ be the true and empirical 0-1 errors.

**Theorem (Bassily-Moran-Nachum-Shafer-Yehudayoff).** (i) There is an absolute constant $C$ such that for every distribution $D$, every $\varepsilon > 0$ and every algorithm with $I(S; \mathcal{A}(S)) \le I$,

$$
\Pr\big( |\operatorname{err}_D(\mathcal{A}(S)) - \operatorname{err}_S(\mathcal{A}(S))| > \varepsilon \big) \le C\,\frac{I + 1}{m\varepsilon^{2}},
$$

and this polynomial dependence on the failure probability is sharp up to constants: there are learners revealing $O(1)$ bits whose true error is at least $1/2$ while their empirical error is $0$ with probability at least $1/m$. (ii) For thresholds $\mathcal{T}_N = \{x \mapsto \mathbf{1}[x \ge t] : t \in [N]\}$ on $[N]$, of VC dimension $1$ when $N \ge 2$, for every $m \ge 2$ there is $N_0(m)$ such that for $N \ge N_0(m)$ every proper consistent learner has a realizable distribution with $I(S; \mathcal{A}(S)) \ge c_m\log\log N$, where $c_m > 0$ and $N_0(m)$ are explicit in the source.

## Expansion

The tail bound in (i) combines the decoupling (Donsker-Varadhan) inequality with a second-moment argument, which is why the dependence on the failure probability is polynomial; for the sharpness take $2^m$ independent fair binary features and the label $0$, with $m \ge 2$. When some feature is zero on all $m$ observations, the learner reports the index of one with probability $2/m$; otherwise it outputs a fixed feature. It reports such an index with probability at least $(2/m)(1 - 1/e)$, and its output has entropy at most $1 + (2/m)m = 3$ bits. The lower bound in (ii) is a Ramsey-type argument: a proper consistent learner on thresholds induces a coloring of sample configurations, and for $N$ large relative to $m$ a large homogeneous set forces the output to reveal the position of a sample point. A good expansion adds pages for information complexity, the decoupling-based tail and the Ramsey argument.

## Depends on

- [Xu–Raginsky mutual-information generalization bound](../../pac-bayes-bounds/information-theoretic-generalization/xu-raginsky-mutual-information-generalization-bound.md)
- [Littlestone Dimension](../../../pac-learning/replicable-private-and-universal-learning/littlestone-dimension.md)

## Proof depends on

- [Information-theoretic decoupling lemma via Donsker–Varadhan](../../pac-bayes-bounds/information-theoretic-generalization/decoupling-lemma-via-donsker-varadhan.md)

## Sources

- Raef Bassily, Shay Moran, Ido Nachum, Jonathan Shafer, Amir Yehudayoff, *Learners that use little information*, Algorithmic Learning Theory (ALT 2018), PMLR 83 (2018), Theorem 8, Section 4.2 and the thresholds lower bound (main theorems). [https://proceedings.mlr.press/v83/bassily18a.html](https://proceedings.mlr.press/v83/bassily18a.html)
