# Ritt’s power and Chebyshev forms for coprime composition degrees

Let $a,b,c,d\in K[X]$ be nonconstant, where $K$ is algebraically closed, and let $a\circ b=c\circ d=f$. Suppose that the characteristic is zero or does not divide $\deg f$, and that

$$\gcd(\deg a,\deg c)=1,\qquad\gcd(\deg b,\deg d)=1.$$

After possibly interchanging the two decompositions, there are degree-one $L_1,L_2,L_3,L_4\in K[X]$ for which the quadruple

$$(L_1\circ a\circ L_2,\ L_2^{-1}\circ b\circ L_3,\ L_1\circ c\circ L_4,\ L_4^{-1}\circ d\circ L_3)$$

has one of the following forms:

1. $(T_n,T_m,T_m,T_n)$ for coprime positive integers $n,m$. Here the normalized Chebyshev polynomials have $T_0=2$, $T_1=X$, and $T_{j+2}=XT_{j+1}-T_j$.
2. $(X^n,\ X^s h(X^n),\ X^s h(X)^n,\ X^n)$ for $n\ge1$, $s\ge0$, $\gcd(n,s)=1$, and $h\in K[X]$ with $h(0)\ne0$.

The shared affine changes at the outside and at the input are part of the statement. The four polynomials are not required to be indecomposable.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Substitution of one univariate polynomial into another](composition.md)
- [Natural degree is multiplicative under polynomial composition](degree.md)
- [Trace formula for the monic Chebyshev polynomials](../../../orthogonal-polynomials/kassel-reutenauer-polynomials/chebyshev-c-eq-trace-pow.md)

## Proof depends on

- [Natural degree is multiplicative under polynomial composition](degree.md)

## Expansion

For the complex proof, the missing steps are the genus-zero ramification count and the passage from the resulting branch data to the power or Chebyshev factors (Zieve–Müller, appendix, pp. 32–34; Lemmas 3.2 and 3.8). For the Chebyshev case the proof recognizes the composite from its branch data and then identifies its two components up to affine changes. Section 5.2, p. 31, attributes the tame positive-characteristic form of Theorem 2.17 to Zannier; it does not transfer Lemma 3.2 to that setting.

## Sources

- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §2.3, Theorem 2.17, p. 11; Chebyshev normalization in §3, p. 12; appendix, pp. 32–36. For the stated algebraically closed fields beyond the complex case, see §5.2, p. 31.
