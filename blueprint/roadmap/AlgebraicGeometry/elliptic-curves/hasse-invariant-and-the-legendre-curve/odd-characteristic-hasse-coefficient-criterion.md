# The odd-characteristic Hasse coefficient criterion

Let $q=p^r$ for an odd prime $p$ and $r\ge1$. Suppose an elliptic curve $E$ over
$\mathbb F_q$ is given by a Weierstrass equation $y^2=f(x)$, where
$f\in\mathbb F_q[x]$ is a cubic with distinct roots over $\overline{\mathbb F}_p$.
Then

$$
E_{\overline{\mathbb F}_p}\text{ is supersingular}
\quad\Longleftrightarrow\quad [x^{p-1}]f(x)^{(p-1)/2}=0.
$$

The coefficient is taken for the given equation, and its vanishing detects
supersingularity over the algebraic closure, including in characteristic $3$.

## Proof sketch

Put $A_p=[x^{p-1}]f(x)^{(p-1)/2}$. The trace congruence identifies the image of
the integer $a_q$ in $\mathbb F_q$ with $\operatorname{Nm}_{\mathbb F_q/\mathbb F_p}(A_p)$,
viewed in $\mathbb F_q$. That norm vanishes exactly when $A_p=0$: it is the product
of the Frobenius conjugates of $A_p$, and every conjugate of a nonzero field element
is nonzero. The image of $a_q$ vanishes exactly when $p\mid a_q$, which is equivalent
to geometric supersingularity by the finite-field trace criterion.

## Depends on

- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [The Frobenius trace modulo p from the Hasse coefficient](frobenius-trace-hasse-coefficient-congruence.md)
- [Supersingularity and divisibility of the Frobenius trace](supersingular-iff-frobenius-trace-divisible.md)

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Theorem V.4.1(a), p. 148, and its proof, pp. 149–150.
