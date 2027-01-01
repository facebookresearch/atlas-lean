# A single central denominator for a Laurent tensor

Let $K$ be a field, $\sigma$ an automorphism of finite order $r$, $F$ its fixed field and $Y=X^r$. Put $A=K[X^{\pm1};\sigma]$ with $Xa=\sigma(a)X$ for $a\in K$, and let $Z=F[Y,Y^{-1}]$ be its center.

The ring map

$$
\iota:A\longrightarrow Q=\operatorname{Frac}(Z)\otimes_Z A,\qquad f\longmapsto 1\otimes f
$$

is injective. Moreover, for every $q\in Q$, there are $f\in A$ and $D\in Z$ with $D\ne 0$ such that

$$
q=D^{-1}\otimes f.
$$

The inverse here is taken in the commutative field $\operatorname{Frac}(Z)$. The numerator may be zero.

## Depends on

- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Extending a skew Laurent ring over its center](central-scalar-extension.md)

## Proof depends on

- [Localization of a module at a multiplicatively closed subset](../../../modules/module-localization.md)
- [Tensoring with a localized semiring localizes a semimodule](localizing-by-tensor-product.md), with $M=A$ and $S=Z\setminus\{0\}$.
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)
- [Every element of the fraction field is a quotient of embedded elements](../../../rings-and-fields/integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* **8** (2021), 1159–1192, §1, p. 1161, for the rings; §1.2, Theorem 1.2.1 and the first paragraph of its proof, p. 1163, for the inclusion and common denominator.
