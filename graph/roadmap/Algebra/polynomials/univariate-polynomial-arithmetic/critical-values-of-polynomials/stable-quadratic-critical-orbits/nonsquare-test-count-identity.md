# Character-product formula for consecutive nonsquare tests

Let $q$ be an odd prime power and let $f\in\mathbb F_q[X]$ be a stable quadratic polynomial. Let $K\ge 1$ be an integer. Define the quadratic character $\chi$ on $\mathbb F_q$ by $\chi(0)=0$, $\chi(y)=1$ for nonzero squares, and $\chi(y)=-1$ for nonsquares, with squares meaning elements of the form $z^2$ for $z\in\mathbb F_q$. Let $T_K=\{x\in\mathbb F_q : \chi(f^{\circ k}(x))=-1\text{ for every integer }1\le k\le K\}$. Then

$$
|T_K|=2^{-K}\sum_{x\in\mathbb F_q}\prod_{k=1}^{K}\bigl(1-\chi(f^{\circ k}(x))\bigr).
$$

The sum and product are taken in $\mathbb Q$.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Composition of regular functions](../../../polynomial-maps-between-affine-spaces/comp.md)
- [Polynomial stability under iteration](stability-under-iteration.md)

## Proof depends on

None.

## Sources

- Alina Ostafe and Igor E. Shparlinski, "On the length of critical orbits of stable quadratic polynomials", Proceedings of the American Mathematical Society 138 (2010), 2653–2656, doi:10.1090/S0002-9939-10-10404-3; arXiv:0909.3972v3, §2, p. 3, equation (3) and its justification.
