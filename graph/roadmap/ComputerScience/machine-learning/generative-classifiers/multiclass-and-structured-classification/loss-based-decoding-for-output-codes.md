# Loss-based decoding bound for output codes

Reducing a multiclass problem to binary problems through a code matrix with positive minimum row distance, loss-based decoding has training error bounded by the average binary loss times the code length over that distance.

**Theorem (Allwein–Schapire–Singer).** Let $K\ge2$, $l\ge1$, and let $M\in\{-1,0,+1\}^{K\times l}$ be a code matrix such that

$$
\rho=\min_{r\ne s}\Delta(M(r),M(s))>0,\qquad\Delta(u,v)=\sum_{j=1}^l\frac{1-u_jv_j}{2},
$$

where zero entries count one half. Let $f_1,\dots,f_l$ be real-valued binary classifiers, $L:\mathbb R\to[0,\infty)$ a loss with $L(0)>0$ and $\frac{L(z)+L(-z)}{2}\ge L(0)$ for all $z$, and define loss-based decoding $\hat y(x)=\arg\min_r\sum_{j=1}^lL\big(M(r,j)f_j(x)\big)$, ties broken arbitrarily. On a training set $\{(x_i,y_i)\}_{i=1}^m$ with $m\ge1$ let

$$
\varepsilon=\frac{1}{ml}\sum_{i=1}^m\sum_{j=1}^lL\big(M(y_i,j)f_j(x_i)\big).
$$

Then

$$
\frac1m\#\{i:\hat y(x_i)\ne y_i\}\le\frac{l\,\varepsilon}{\rho\,L(0)}.
$$

The bound covers one-versus-all, all-pairs and random code matrices; Hamming decoding satisfies the same bound with an extra factor of $2$. If $\rho=0$ the ratio bound is undefined and no such guarantee is claimed.

## Expansion

For a misclassified example, compare the decoded row $r$ with the true row $y_i$: the loss sum for the true row is at least that for $r$. Sum the two rows' losses and use $\frac{L(z)+L(-z)}{2}\ge L(0)$ on every column where the rows differ (and half that on columns with a zero) to show the true row's loss is at least $\rho L(0)$. Summing over misclassified examples and dividing by $ml$ gives the bound.

## Depends on

- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)

## Proof depends on

- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)

## Sources

- E. L. Allwein, R. E. Schapire and Y. Singer, *Reducing multiclass to binary: a unifying approach for margin classifiers*, Journal of Machine Learning Research 1 (2000), Section 4 (training error bounds for loss-based and Hamming decoding). [https://jmlr.org/papers/v1/allwein00a.html](https://jmlr.org/papers/v1/allwein00a.html)
