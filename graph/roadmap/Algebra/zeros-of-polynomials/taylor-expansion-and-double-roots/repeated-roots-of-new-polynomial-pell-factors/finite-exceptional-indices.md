# Only finitely many new Pell parts have a repeated factor

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. The set of positive integers $n$ for which $v_n^{\mathrm{new}}$ has a repeated factor in $\mathbb C[t]$ is finite.

The quantifier here is over the **new parts**. It does not say that only finitely many whole polynomials $v_n$ have a repeated factor: an old factor can occur again at a later index.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)

## Proof depends on

- [A degree bound for the distinct repeated Pell roots](bounded-repeated-roots.md)
- [Different Pell indices select disjoint root sets](distinct-new-fibers.md)
- [A repeated root at the first Pell index](first-index.md)
- [Repeated roots of a Pell term come from new parts at divisor indices](repeated-roots-at-divisor-indices.md)

## Expansion


The [divisor-index comparison](repeated-roots-at-divisor-indices.md) identifies the union of repeated-root sets of the new parts with the union for the whole Pell terms. To finish the argument of Kalaydzhieva’s Corollary 2.4 (§2.2, p. 9), use the degree bound, including the separate first-index case, to make this common set finite. Disjointness of the new-part root sets then ensures that each root can witness at most one exceptional index.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), Proc. Amer. Math. Soc. 150 (2022), 3771–3785; arXiv:2101.12180v1, §2.2, Corollary 2.4 and its proof, p. 9, together with the divisor-index factorization (3), p. 5.
