# Squared deviation from a scalar at a unit vector is the vector variance plus the squared distance to the expectation

Let $E$ be a complex inner product space whose inner product is conjugate-linear in its first entry and linear in its second, and let $T:E\to E$ be a linear map. For a unit vector $x\in E$ put $q_x=\langle x,Tx\rangle$ and $v_T(x)=\|Tx\|^2-|q_x|^2$. Then for every $c\in\mathbb C$

$$
\|(T-cI)x\|^2=v_T(x)+|q_x-c|^2 .
$$

In particular, taking $c=q_x$, one gets $v_T(x)=\|Tx-q_xx\|^2\ge0$, and $\|(T-cI)x\|\ge|q_x-c|$ for every $c$.

Here $q_x$ is complex in general; it is the complex conjugate of the value $\langle Tx,x\rangle$ that defines the [numerical range](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-range.md). The statement is empty when $E=\{0\}$, which has no unit vectors.

## Depends on

- [Positive-definite real or complex inner product](../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md): the inner product and its induced norm $\|y\|^2=\langle y,y\rangle$.
- [Numerical range](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-range.md), for the comparison of conventions above.

## Proof depends on

- Expanding $\|Tx-cx\|^2$ by sesquilinearity, with $\|x\|=1$; no further result is used.

## Expansion

- Formalize the identity for a bounded operator on a complex Hilbert space.

## Sources

- Derived here.
