# The two de Rham differential constructions agree

For commutative rings $R,B$ and an $R$-algebra $B$, let $d_{\Omega,p}$ be the ordinary de Rham differential on $\bigwedge_B^p\Omega_{B/R}$ and let $d_{\wedge}$ be the exterior-algebra derivation normalized by $d_{\wedge}(b)=db$ and $d_{\wedge}(db)=0$. For every $p\ge0$, the canonical degree inclusions satisfy $i_{p+1}\circ d_{\Omega,p}=d_{\wedge}\circ i_p$. This compares the differential maps on the same forms.

## Proof sketch

The exterior derivation preserves the next exterior degree and is R-linear by its base-scalar formula. Both maps send every generator b0 db1 wedge ... wedge dbp to db0 wedge ... wedge dbp. Apply the ported differential uniqueness theorem, using the spanning of these coefficient/differential generators. This also transfers the global graded Leibniz formula to the fixed ported complex.

## Depends on

- [De Rham Complex](../../not-yet-classified/complex/de-rham-complex.md)

## Proof depends on

- [De Rham Differential unique](../../not-yet-classified/basic/de-rham-differential-unique.md)
- [The de Rham formula on generators](../../not-yet-classified/de-rham/de-rham-smul-multi.md)
- [De Rham mem exterior Power](../../not-yet-classified/de-rham/de-rham-mem-exterior-power.md)
- [De Rham algebra Map smul](../../not-yet-classified/de-rham/de-rham-algebra-map-smul.md)
- [De Rham mul](../../not-yet-classified/de-rham/de-rham-mul.md)

## Sources

- Atlas maintained native de Rham source at public b8fb963cde568fcf83ffb3550b6d49c6e354c15d — [source edition](https://github.com/facebookresearch/atlas-lean/blob/b8fb963cde568fcf83ffb3550b6d49c6e354c15d/MathlibExt/RingTheory/DeRhamSource/Complex.lean), deRhamComplex and its generator rule; Basic.lean deRhamDifferential_unique; Kaehler/DeRham.lean deRham_mul, degree preservation, scalar linearity and generator formula.
