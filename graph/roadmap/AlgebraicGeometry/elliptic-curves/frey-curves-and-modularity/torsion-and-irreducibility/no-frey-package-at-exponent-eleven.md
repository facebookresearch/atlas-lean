# No Frey package at exponent eleven

No Frey package has exponent $p=11$. That is, there are no nonzero integers $a,b,c$ satisfying all four conditions

$$
a^{11}+b^{11}=c^{11},\qquad \gcd(a,b)=1,\qquad a\equiv 3\pmod 4,\qquad 2\mid b.
$$

## Depends on

- [Frey package](../frey-curves/frey-package.md)

## Proof depends on

- [Natural and integer forms of Fermat's assertion](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-natural-and-integer-forms.md)
- [Fermat’s equation at exponent 11](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-prime-exponents/fermat-equation-at-exponent-11.md)

## Sources

- [ATLAS, *FreyCurve.lean* (2026), `FreyPackage`, lines 77–90][atlasLean696b1189] supplies the definition and normalization of the package. The nonexistence result is derived here.

[atlasLean696b1189]: https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/AlgebraicGeometry/EllipticCurve/FreyCurve.lean#L77-L90
