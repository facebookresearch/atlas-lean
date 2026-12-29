# Equal reduced composites have proportional numerators

**Lemma (Beals, Wetherell and Zieve, first proof of Theorem 3.1).** Let $K$ be a field, let $x$ and $T$ be indeterminates, and let $f_1,f_2\in K[x]$ be nonconstant. For each $i\in\{1,2\}$, let $a_i,b_i\in K[T]$ be relatively prime, with $b_i\ne 0$. If the two fractions

$$
\frac{a_1(f_1(x))}{b_1(f_1(x))}
\quad\text{and}\quad
\frac{a_2(f_2(x))}{b_2(f_2(x))}
$$

have the same nonconstant value in the fraction field $K(x)$ of $K[x]$, then $a_1(f_1(x))=c\,a_2(f_2(x))$ for some nonzero $c\in K$.

**Proof.** Write $A_i=a_i(f_i(x))$ and $B_i=b_i(f_i(x))$. Cross-multiplication gives $A_1B_2=A_2B_1$. Coprimality is preserved by substitution, so $A_1$ and $B_1$ are relatively prime. Bézout’s identity then gives $A_1\mid A_2$. Interchanging the two expressions gives $A_2\mid A_1$. The numerators are nonzero, so they differ by a unit of $K[x]$, which is a nonzero element of $K$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Coprimality is preserved by polynomial substitution](coprime-substitution.md)
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)

## Sources

- Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, [*Polynomials with a common composite*](https://doi.org/10.1007/s11856-009-0105-y), *Israel Journal of Mathematics* **174** (2009), 93–117. Theorem 3.1, first proof, from the cross-multiplied identity through the proportionality of the numerators, §3, p. 4 of [arXiv:0707.1552v2](https://arxiv.org/pdf/0707.1552v2#page=4).
