# Translation of the partial fraction belonging to a chosen factor

Let $K$ be a field, let $N,D\in K[t]$ with $D\ne0$, and take a polynomial factor $D_1$ of $D$ such that $D_1$ and $E=D/D_1$ are coprime. In the decomposition

$$\frac{N}{D}=P+\frac{U}{D_1}+\frac{V}{E},$$

with $P,U,V\in K[t]$ and the two fractions proper (zero numerators are allowed), write $\operatorname{Frac}(N/D,D_1)=U/D_1$. For $b\in K$, let $\tau_bF(t)=F(t+b)$ on rational functions. Then

$$\operatorname{Frac}(N/D,D_1)=\tau_{-b}\!\left(\operatorname{Frac}\!\left(\tau_b(N/D),\tau_b D_1\right)\right).$$

The chosen factor is translated along with the rational function. The shift back by $-b$ recovers the component in the original variable.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial shift](../../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md), for substitution of $t+b$ in the numerator and denominator.
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)

## Proof depends on

- [Splitting a fraction over two monic factors](../splitting-a-fraction-over-two-monic-factors.md): divide each factor by its leading coefficient and scale the dividend by the reciprocal of their product.
- [Uniqueness of partial fractions over two monic factors](../uniqueness-for-two-monic-factors.md): with $D_1=aA$ and $E=cB$ for monic $A,B$, compare the numerators $U/a$ and $V/c$ over $A$ and $B$.
- [Taylor shift of a polynomial equals composition with translation](../../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift-eq-taylor.md).
- [A Taylor shift preserves polynomial degree](../../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/degree-of-a-taylor-shift.md): both strict degree bounds survive translation, including when a numerator is zero.
- [The inverse of a Taylor shift](../../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/inverse-of-a-taylor-shift.md): the inverse substitution also acts on fractions, since nonzero denominators stay nonzero.
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), for preservation of coprimality under the substitution.

## Expansion

Check the two-factor specialization of Xin, Lemma 2-4.4 (p. 74), with nonmonic factors and zero numerators. Formalize Xin’s translation and inverse translation from Lemma 2-4.9 (pp. 78–79), including preservation of properness.

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, Lemma 2-4.9 and the translation argument on pp. 78–79; the chosen component is defined on pp. 74–75.
