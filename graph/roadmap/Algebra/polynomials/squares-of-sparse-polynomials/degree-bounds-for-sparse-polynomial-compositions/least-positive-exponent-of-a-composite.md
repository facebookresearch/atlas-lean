# The least positive exponent of a sparse composite polynomial

Let $k$ be a field of characteristic zero and let $f,g,h\in k[x]$ satisfy $f(x)=g(h(x))$. Let $\ell>0$ be the number of positive exponents in $f$ with nonzero coefficient, and let $m_0$ be the least of them. Suppose that $h$ is not of the form $ax^m+b$ with $a,b\in k$ and an integer $m\ge1$, and let $r\ge1$ be the order of vanishing of $h(x)-h(0)$ at $x=0$. Then

$$
m_0\le(\ell-1)\,r\le(\ell-1)(\deg h-1).
$$

In particular $\ell\ge2$: a composite with one nonconstant term has an inner polynomial of the form $ax^m+b$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)

## Proof depends on

- [Hajós’s multiplicity bound at a nonzero point](../sparse-rational-compositions/multiplicity-at-a-nonzero-point.md), over an algebraic closure of $k$, at a nonzero root of $h(x)-h(0)$
- [Algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Expansion

Compare the statement with Lemma 2 of the cited article, whose bound may be stated in another form.

## Sources

- Umberto Zannier, *On the number of terms of a composite polynomial*, *Acta Arithmetica* **127** (2007), no. 2, 157–167, <https://doi.org/10.4064/aa127-2-5>, Lemmas 1–2 and the corollary to Lemma 1, pp. 159–160, for the least positive exponent of a composite.
- The form given here and its proof are derived here.
