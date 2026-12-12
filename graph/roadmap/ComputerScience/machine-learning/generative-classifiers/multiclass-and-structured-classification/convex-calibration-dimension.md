# Convex calibration dimension of multiclass losses

The convex calibration dimension of a multiclass loss matrix, the least dimension of a convex calibrated surrogate, is bounded above by the loss's affine dimension and below via feasible subspace dimensions.

**Theorem (Ramaswamy–Agarwal).** Let $\mathbf L\in\mathbb R_+^{K\times n}$ be a target loss matrix, $L_{y,t}$ the loss of prediction $t\in\{1,\dots,n\}$ on label $y\in\{1,\dots,K\}$. A surrogate $\psi:\mathbb R^d\to\mathbb R_+^K$ with prediction map $\operatorname{pred}:\mathbb R^d\to\{1,\dots,n\}$ is $\mathbf L$-calibrated if for every $p\in\Delta_K$, $\inf\{\langle p,\psi(u)\rangle:\operatorname{pred}(u)\notin\arg\min_t(p^\top\mathbf L)_t\}>\inf_u\langle p,\psi(u)\rangle$. The convex calibration dimension $\operatorname{CCdim}(\mathbf L)$ is the least $d$ admitting a convex $\mathbf L$-calibrated surrogate on $\mathbb R^d$. Then:

1. $\operatorname{CCdim}(\mathbf L)\le\operatorname{affdim}(\mathbf L)$, the dimension of the affine hull of the columns of $\mathbf L$;
2. for every $p\in\Delta_K$ and every prediction $t$ optimal at $p$, $\operatorname{CCdim}(\mathbf L)\ge\|p\|_0-\mu_{\mathcal Q_t}(p)-1$, where $\mathcal Q_t=\{q\in\Delta_K:t\in\arg\min_s(q^\top\mathbf L)_s\}$ and $\mu_{\mathcal Q_t}(p)$ is the feasible subspace dimension of $\mathcal Q_t$ at $p$ (the dimension of the subspace of directions $v$ with $p\pm\epsilon v\in\mathcal Q_t$ for small $\epsilon>0$);
3. in particular $\operatorname{CCdim}$ of the $K$-class 0–1 loss is $K-1$.

## Expansion

Define trigger probability sets $\mathcal Q_t$, the calibration condition and feasible subspace dimensions. For the upper bound, construct a least-squares-type surrogate in coordinates of the affine hull of $\mathbf L$'s columns and verify calibration. For the lower bound, take the subdifferential of a convex calibrated surrogate at a minimizer for $p$ and show that the set of distributions sharing that minimizer contains a neighborhood of $p$ of dimension at least $\|p\|_0-d-1$ inside $\mathcal Q_t$. Specialize to the 0–1 loss at the uniform distribution.

## Depends on

- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Proof depends on

- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Sources

- H. G. Ramaswamy and S. Agarwal, *Convex calibration dimension for multiclass loss matrices*, Journal of Machine Learning Research 17 (2016), Sections 4–5 (upper and lower bounds and examples). [https://jmlr.org/papers/v17/14-316.html](https://jmlr.org/papers/v17/14-316.html)
