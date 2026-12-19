# Exact multiplicity at a critical point of the first coordinate

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. Fix an index $n>1$. A repeated root $\alpha$ of $v_n^{\mathrm{new}}$ must satisfy $u'(\alpha)=0$ and $u(\alpha)=\cos(\pi r/n)$ for some $1\le r<n$ coprime to $n$. Conversely, suppose $u(\alpha)$ has that value and $\alpha$ is a zero of $u'$ of multiplicity exactly $k\ge1$. Then $\alpha$ has multiplicity exactly $k+1$ in $v_n^{\mathrm{new}}$:

$$(t-\alpha)^{k+1}\mid v_n^{\mathrm{new}}(t),\qquad (t-\alpha)^{k+2}\nmid v_n^{\mathrm{new}}(t).$$

The order $k$ refers to the formal derivative of $u$, not to the derivative of $v_n$. This test concerns the new part at $n>1$, not $v_1=v$.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)
- [Different Pell indices select disjoint root sets](distinct-new-fibers.md)
- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)

## Proof depends on

- [Primitive cosine factors of the polynomial Pell sequence](new-pell-part-and-divisor-product.md)
- [Different Pell indices select disjoint root sets](distinct-new-fibers.md)
- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)

The double-root test identifies a repeated zero; for its exact order one also needs that differentiation lowers a positive vanishing order by one in characteristic zero.

## Expansion

Compare the order of the unique vanishing fiber factor with the derivative order over $\mathbb C$ in Kalaydzhieva, §2.2, p. 9, after Corollary 2.4.

## Related results

- [Which fibers of a polynomial have a repeated root?](https://github.com/facebookresearch/atlas-lean/blob/b8be99fb6537bc582fa7e5df56e944a6ed7d077e/graph/roadmap/Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/critical-values-of-iterated-polynomial-fibers/repeated-root-fibers.md)

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), arXiv:2101.12180v1, §2.2, proof of Theorem 2.3 and the multiplicity paragraph following the proof of Corollary 2.4, pp. 8–9.
- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://doi.org/10.1090/proc/15994), Proc. Amer. Math. Soc. 150 (2022), no. 9, pp. 3771–3785 (not read; unverified).
