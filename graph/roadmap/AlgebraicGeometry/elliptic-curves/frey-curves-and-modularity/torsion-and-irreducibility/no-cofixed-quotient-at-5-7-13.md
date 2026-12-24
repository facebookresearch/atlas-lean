# No cofixed quotient of Frey torsion at 5, 7 or 13

Let $(a,b,c,p)$ be a Frey package: $a,b,c$ are nonzero integers, $p\ge 5$ is prime,
$a^p+b^p=c^p$, $\gcd(a,b)=1$, $a\equiv 3\pmod 4$ and $2\mid b$.
Suppose $p\in\{5,7,13\}$. Let $E$ be the rational Frey curve

$$
y^2+xy=x^3+\frac{b^p-1-a^p}{4}x^2-\frac{a^p b^p}{16}x.
$$

Write $V$ for the $\mathbb F_p$-space of points killed by $p$ in the group of
nonsingular points of $E$ over an algebraic closure $\overline{\mathbb Q}$ of
$\mathbb Q$, with the point at infinity as identity. Let
$G=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ act on coordinates,
fixing the point at infinity.

There is no nonzero proper $G$-stable $\mathbb F_p$-subspace $L$ of $V$ such
that $G$ acts trivially on $V/L$, that is, such that $\sigma x-x\in L$ for
every $\sigma\in G$ and every $x\in V$.
No Frey package has exponent 5, 7 or 13, by Fermat's Last Theorem at those exponents, so the statement holds vacuously.

## Depends on

- [Frey package](../frey-curves/frey-package.md)
- [Rational Frey curve](../frey-curves/frey-curve.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Cofixed quotient predicate](frey-torsion-and-cofixed-lines.md)

## Proof depends on

- [Exclusion of a Frey exponent by Fermat's Last Theorem](frey-exponent-exclusion.md)
- [Fermat's Last Theorem at 5](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-last-theorem-five.md)
- [Fermat's equation at 7](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-prime-exponents/fermat-equation-at-exponent-7.md)
- [Fermat's equation at 13](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-prime-exponents/fermat-equation-at-exponent-13.md)

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [`FreyPackage.frey_no_cofixed_small`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_frey_no_cofixed_small.lean#L13), [proof](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FreyPackage_frey_no_cofixed_small.lean#L25-L29), [proof outline, step 3](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md#L22-L37) and [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#L30-L46).
- In the same development: [the rational equation](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_FreyPackage.lean#L90-L95), [the action and stability condition](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_GaloisRep.lean#L24-L70) and [the quotient condition](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_CofixedLine.lean#L15-L18).
