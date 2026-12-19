# Squared loss comparisons on a block

Let $B$ be a finite set of $m\ge 1$ indices and let $x_i\in\mathbb R^d$
for $i\in B$, where $d\ge 1$ is an integer. Write $z=m^{-1}\sum_{i\in B}x_i$
for the block mean. For all $a,b\in\mathbb R^d$, using the Euclidean norm
and inner product,

$$
\begin{aligned}
\frac{1}{m}\sum_{i\in B}\bigl(\|x_i-a\|_2^2-\|x_i-b\|_2^2\bigr)
&=\|a-b\|_2^2-2\langle z-b,a-b\rangle\\
&=\|z-a\|_2^2-\|z-b\|_2^2.
\end{aligned}
$$

In particular, the average loss difference is positive exactly when $z$ is
strictly closer to $b$ than to $a$.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Lugosi and S. Mendelson, *Sub-Gaussian estimators of the mean of a random vector*, [arXiv:1702.00482v1](https://arxiv.org/abs/1702.00482v1) (2017), proof of Theorem 2, p. 10, for the identity and strict comparison.
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, [arXiv:1906.04280v1](https://arxiv.org/abs/1906.04280v1) (2019), §3.4, (3.4), p. 26, and proof of Theorem 9, p. 30, for the same comparison in the radius tournament.
