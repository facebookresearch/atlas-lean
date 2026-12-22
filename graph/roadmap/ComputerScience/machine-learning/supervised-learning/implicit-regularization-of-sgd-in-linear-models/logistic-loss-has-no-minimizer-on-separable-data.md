# Logistic loss has no minimizer on separable data

Let $n \ge 1$ and $d \ge 0$ be integers. Suppose the examples $(x_i,y_i)_{i=1}^n$ with
$x_i \in \mathbb{R}^d$ and $y_i \in \{-1,1\}$ are linearly separable: there is a
$w^\star \in \mathbb{R}^d$ such that $y_i \langle w^\star,x_i \rangle > 0$ for every $i$
(a condition that cannot hold when $d=0$). Then the logistic loss

$$\mathcal{L}(w) = \sum_{i=1}^n \log(1 + e^{-y_i \langle w,x_i \rangle})$$

has infimum $0$ over $\mathbb{R}^d$ and no minimizer.

The linked lemma uses binary labels $b_i \in \{0,1\}$, with $y_i = 2b_i - 1$.
For $z_i = \langle w,x_i \rangle$, its negative log-likelihood term
$\log(1+e^{z_i}) - b_i z_i$ equals $\log(1+e^{-y_i z_i})$.

## Proof

$\mathcal{L}(w) > 0$ for every $w$, since each term is positive. Along $c w^\star$ each margin $y_i \langle c w^\star, x_i \rangle$ tends to $+\infty$ as $c \to \infty$, so every term,
and hence $\mathcal{L}(c w^\star)$, tends to $0$.

## Related topics

- [Implicit bias of GD on separable logistic regression](implicit-bias-of-gd-on-separable-logistic-regression.md)

## Sources

- D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The implicit bias of gradient descent on separable data*, JMLR 19 (2018). Background reference.
