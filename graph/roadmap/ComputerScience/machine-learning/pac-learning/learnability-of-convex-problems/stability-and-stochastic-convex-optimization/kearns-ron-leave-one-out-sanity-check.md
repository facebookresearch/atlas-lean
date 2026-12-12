# Kearns-Ron sanity-check bounds for leave-one-out cross-validation

For error-stable algorithms, and in particular empirical risk minimization over a VC class, the leave-one-out estimate is never much worse than the training error as an estimate of the true error.

Let $\mathcal{H}$ be a class of $\{0,1\}$-valued classifiers of VC dimension $d \ge 1$, $n \ge 2$, $A$ an algorithm returning a hypothesis $A(S) \in \mathcal{H}$ that exactly minimizes the training error on the sample $S$ of $n$ i.i.d. labeled examples (with a fixed tie-breaking rule), $\varepsilon(h)$ the true error, $\hat\varepsilon(h)$ the training error on $S$, and

$$
\hat\varepsilon_{\mathrm{loo}}(A, S) = \frac1n\sum_{i=1}^{n}\mathbf{1}\big[A(S^{i})(x_i) \ne y_i\big],
$$

where $S^{i}$ omits the $i$-th example.

**Theorem (Kearns-Ron).** There is an absolute constant $C$ such that for every distribution and every $\delta \in (0,1)$, with probability at least $1 - \delta$,

$$
\big| \hat\varepsilon_{\mathrm{loo}}(A, S) - \varepsilon(A(S)) \big| \le \frac{C}{\delta}\sqrt{\frac{(d + 1)\log n}{n}} .
$$

## Expansion

Summand comparison: write $\ell_i = \mathbf{1}[A(S)(x_i) \ne y_i]$ and $\ell'_i = \mathbf{1}[A(S^i)(x_i) \ne y_i]$. Since $A(S)$ minimizes training error on $S$ and $A(S^i)$ on $S^i$, $n\hat\varepsilon(A(S)) \le n\hat\varepsilon_S(A(S^i)) = (n-1)\hat\varepsilon_{S^i}(A(S^i)) + \ell'_i \le (n-1)\hat\varepsilon_{S^i}(A(S)) + \ell'_i = n\hat\varepsilon(A(S)) - \ell_i + \ell'_i$, so $\ell'_i \ge \ell_i$ and $\hat\varepsilon_{\mathrm{loo}} \ge \hat\varepsilon(A(S))$. By the VC inequality $\hat\varepsilon(A(S)) \ge \varepsilon(A(S)) - O(\sqrt{d\log n/n})$ with high probability, giving the lower side. For the upper side, $\mathbb{E}\hat\varepsilon_{\mathrm{loo}} = \mathbb{E}\varepsilon(A(S_{n-1}))$, which uniform convergence relates to $\mathbb{E}\varepsilon(A(S))$ and to $\mathbb{E}\hat\varepsilon(A(S))$ up to $O(\sqrt{d\log n/n})$; Markov's inequality applied to the nonnegative variable $\hat\varepsilon_{\mathrm{loo}} - \hat\varepsilon(A(S))$ yields the $1/\delta$ dependence. A good expansion adds a page for the leave-one-out comparison for exact ERM.

## Depends on

- [Leave One Out Risk](../../../generalization-bounds-and-concentration/algorithmic-stability/leave-one-out-risk.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Leave One Out Risk](../../../generalization-bounds-and-concentration/algorithmic-stability/leave-one-out-risk.md)

## Sources

- Michael Kearns, Dana Ron, *Algorithmic stability and sanity-check bounds for leave-one-out cross-validation*, Neural Computation 11(6) (1999), main sanity-check theorems for leave-one-out with error stability and ERM over VC classes (Sections 4-5). <https://doi.org/10.1162/089976699300016304>
