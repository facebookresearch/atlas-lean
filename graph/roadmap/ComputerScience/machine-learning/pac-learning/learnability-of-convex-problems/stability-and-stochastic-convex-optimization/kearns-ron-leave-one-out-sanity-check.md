# Kearns-Ron sanity-check bounds for leave-one-out cross-validation

For exact empirical risk minimization over a class of finite VC dimension, under the measurability assumptions below, the leave-one-out estimate is close to the true error with high probability, with a bound not much worse than that for the training error. The same holds for an error-stable algorithm with outputs in such a class if its leave-one-out estimate rarely falls much below its training error; error stability alone does not suffice.

Let $\mathcal{H}$ be a class of measurable $\{0,1\}$-valued classifiers of VC dimension $d \ge 1$, $n \ge 2$, $A$ an algorithm that for every sample of size $n$ or $n - 1$ returns a hypothesis in $\mathcal{H}$ with exactly minimal training error on that sample (with a fixed tie-breaking rule), the prediction map $(S, x) \mapsto A(S)(x)$ being jointly measurable for both sample sizes, $S$ a sample of $n$ i.i.d. labeled examples, $\varepsilon(h)$ the true error, $\hat\varepsilon(h)$ the training error on $S$, and

$$
\hat\varepsilon_{\mathrm{loo}}(A, S) = \frac1n\sum_{i=1}^{n}\mathbf{1}\big[A(S^{i})(x_i) \ne y_i\big],
$$

where $S^{i}$ omits the $i$-th example.

**Theorem (Kearns-Ron).** There is an absolute constant $C$ such that for every distribution and every $\delta \in (0,1)$, with probability at least $1 - \delta$,

$$
\big| \hat\varepsilon_{\mathrm{loo}}(A, S) - \varepsilon(A(S)) \big| \le \frac{C}{\delta}\sqrt{\frac{(d + 1)\log n}{n}} .
$$

An algorithm is error-stable if deleting an example changes the true error of its output only slightly, outside an event of small probability. This alone gives no such bound. With a single input, independent fair labels and the two constant classifiers, let the algorithm predict the parity of its training labels. Both classifiers have true error $1/2$, so no deletion changes the true error. But every held-out prediction is wrong exactly when the parity of all $n$ labels is $1$, so $\hat\varepsilon_{\mathrm{loo}}$ is $0$ or $1$ on every sample.

## Expansion

Summand comparison: write $\ell_i = \mathbf{1}[A(S)(x_i) \ne y_i]$ and $\ell'_i = \mathbf{1}[A(S^i)(x_i) \ne y_i]$. Since $A(S)$ minimizes training error on $S$ and $A(S^i)$ on $S^i$, $n\hat\varepsilon(A(S)) \le n\hat\varepsilon_S(A(S^i)) = (n-1)\hat\varepsilon_{S^i}(A(S^i)) + \ell'_i \le (n-1)\hat\varepsilon_{S^i}(A(S)) + \ell'_i = n\hat\varepsilon(A(S)) - \ell_i + \ell'_i$, so $\ell'_i \ge \ell_i$ and $\hat\varepsilon_{\mathrm{loo}} \ge \hat\varepsilon(A(S))$. By the VC inequality for the selected hypothesis $\hat\varepsilon(A(S)) \ge \varepsilon(A(S)) - O(\sqrt{d\log n/n})$ with high probability, giving the lower side. (Compare $S$ with an independent second sample and exchange paired points at random: on the pooled points only finitely many label patterns of $\mathcal{H}$ occur, and the growth function counts them. So the joint measurability of the predictions is enough, and no supremum over $\mathcal{H}$ has to be measurable.) For the upper side, $\mathbb{E}\hat\varepsilon_{\mathrm{loo}} = \mathbb{E}\varepsilon(A(S_{n-1}))$, which uniform convergence relates to $\mathbb{E}\varepsilon(A(S))$ and to $\mathbb{E}\hat\varepsilon(A(S))$ up to $O(\sqrt{d\log n/n})$; Markov's inequality applied to the nonnegative variable $\hat\varepsilon_{\mathrm{loo}} - \hat\varepsilon(A(S))$ yields the $1/\delta$ dependence. For an error-stable algorithm with outputs in $\mathcal{H}$ and the same measurability whose leave-one-out estimate is at least its training error, up to a small error and outside an event of small probability, the same steps apply; the errors and probabilities in these two assumptions are added to $\sqrt{(d + 1)\log n/n}$ in the bound. A good expansion adds a page for the leave-one-out comparison for exact ERM.

## Depends on

- [Leave One Out Risk](../../../generalization-bounds-and-concentration/algorithmic-stability/leave-one-out-risk.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Leave One Out Risk](../../../generalization-bounds-and-concentration/algorithmic-stability/leave-one-out-risk.md)

## Sources

- Michael Kearns, Dana Ron, *Algorithmic stability and sanity-check bounds for leave-one-out cross-validation*, Neural Computation 11(6) (1999), main sanity-check theorems for leave-one-out with error stability and ERM over VC classes (Sections 4-5). <https://doi.org/10.1162/089976699300016304>
