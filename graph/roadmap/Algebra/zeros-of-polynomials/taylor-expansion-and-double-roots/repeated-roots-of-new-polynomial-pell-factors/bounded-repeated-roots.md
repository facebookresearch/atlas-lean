# A degree bound for the distinct repeated Pell roots

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. Let $\mathcal R(D)$ be the set of points $\alpha\in\mathbb C$ at which at least one $v_n$, $n\ge1$, has a repeated root. Equivalently, take the union of the repeated-root sets of the new parts, including $v_1^{\mathrm{new}}=v$. Then every such point is a zero of $u'$ and

$$\#\mathcal R(D)\le\deg(u)-1.$$

Here $u'$ is the formal derivative of $u$. For each positive integer $n$, $v_n$ is the coefficient of the formal square root $\sqrt D$ in $(u+v\sqrt D)^n$. Its new part $v_n^{\mathrm{new}}$ retains the linear factors absent from all earlier terms, with their full multiplicities in $v_n$.

The bound counts distinct complex numbers $\alpha$, not pairs $(n,\alpha)$, indices of whole solutions, or a sum of multiplicities over $n$.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)
- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)

## Proof depends on

- [A repeated root at the first Pell index](first-index.md)
- [Exact multiplicity at a critical point of the first coordinate](local-multiplicity.md)
- [Different Pell indices select disjoint root sets](distinct-new-fibers.md)
- [Primitive cosine factors of the polynomial Pell sequence](new-pell-part-and-divisor-product.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md)
- [Root multiplicity in a product](multiplicities-and-distinct-roots/product-multiplicity.md)
- [Degree of the formal derivative of a nonconstant polynomial](multiplicities-and-distinct-roots/derivative-degree.md)
- [Membership in the multiset of roots](multiplicities-and-distinct-roots/root-membership.md)
- [The number of distinct elements of a multiset](multiplicities-and-distinct-roots/distinct-elements.md)

## Expansion

- Nonconstancy of the first coordinate $u$.
- At roots of $v$ the value of $u$ is $1$ or $-1$, neither of which occurs among the primitive cosine values at index greater than one.
- Equality of the repeated-root set of $v_n$ with the union of the repeated-root sets of $v_m^{\mathrm{new}}$ over the positive divisors $m$ of $n$.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), arXiv:2101.12180v1, introduction, Theorem 0.1, p. 2; §2.2, discussion before Theorem 2.3 and that theorem and proof, pp. 8–9.
- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://doi.org/10.1090/proc/15994), Proc. Amer. Math. Soc. 150 (2022), no. 9, pp. 3771–3785 (not read; unverified).
