# A skew Laurent polynomial has a common central multiple on both sides

Let $K$ be a field and $\sigma$ an automorphism of $K$ of finite order $r$. Write $F=\{a\in K:\sigma(a)=a\}$ and $B=K[X^{\pm1};\sigma]$, with $Xa=\sigma(a)X$ for $a\in K$. Set $Y=X^r$.

For every nonzero $f\in B$ there are $g\in B$ and a nonzero element $N$ of the center $F[Y,Y^{-1}]$ such that

$$
fg=N=gf.
$$

The same factor $g$ works on both sides.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [A relation among central powers modulo a principal right ideal](central-power-relation.md)

## Proof depends on

- [A relation among central powers modulo a principal right ideal](central-power-relation.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* 8 (2021), 1159–1192, §1, p. 1161, for the ring and its center; §1.2, Lemma 1.2.2 and its proof, p. 1163. In the nonzero case the proof takes $N$ from the nontrivial polynomial relation, writes $fg=N$ and obtains $gf=N$ by cancellation. The proof of Theorem 1.2.1 on the same page uses $N^{-1}$.
