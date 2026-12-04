# The disk and sphere bundles give the cyclic homotopy cofiber

For $p$ prime, the maps

$$
S(\lambda^{\otimes p})_+\longrightarrow D(\lambda^{\otimes p})_+
\longrightarrow\operatorname{Th}(\lambda^{\otimes p})
$$

form a based homotopy-cofiber sequence. Radial contraction of each disk identifies $D(\lambda^{\otimes p})$ with $\mathbb{CP}^\infty$. Together with the lens classifier this gives $BC_p{}_+\to\mathbb{CP}^\infty_+\to\operatorname{Th}(\lambda^{\otimes p})$, whose right-hand map is represented by the zero section and quotient.

## Proof sketch

On the fiber disk put u(z)=min(1,2(1−|z|)) and h_t(z)=((1−t)+t/max(|z|,1/2))z. These data are circle-equivariant; u^(-1)(0)=S^1, h fixes S^1, and h_1 lands in S^1 when u<1. They descend to the line-power bundle. The cylinder retract is given, for u>0 and t≤u, by (h_(t/u)(z),0), and for t≥u by (h_1(z),t−u), with the fixed sphere clause when u=0. For |z|>1/2, the first piece has radius |z|+t/2, which makes continuity at u=0 and at the switch explicit; for |z|≤1/2 the first piece is (1+t)z in the bottom disk. The pieces agree on t=u and are continuous, so the pair has the homotopy extension property. Compact-cylinder product agreement gives this in the actual underlying topology. Its based mapping-cone model collapses the contractible cone to the Thom quotient: the cone inclusion is the pushout of the sphere-bundle cofibration, hence again has the extension property, and Hatcher0.17 applies. Radial disk contraction is equivariant and covers the identity on the base.

## Depends on

- [dual line inverse character model](dual-line-inverse-character-model.md)
- [thom space](../thom-space.md)
- [cofibration](../../homotopy-theory/cofibration.md)

## Proof depends on

- [locally compact factor k product](../../../compactness/compactly-generated-spaces/locally-compact-factor-k-product.md)
- [line power sphere lens homeomorphism](line-power-sphere-lens-homeomorphism.md)
- [infinite lens cyclic classifier](infinite-lens-cyclic-classifier.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press2002; checked author book edition. — [checked source](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Homotopy-extension retract criterion p.14; Proposition0.17 and proof pp.15–16, contraction/quotient equivalence; the bundle cylinder retraction is explicitly supplied here.
- C.Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Lemma3.11 pp.337–338, stated cyclic disk/sphere cofiber; the inverse-p associated action is fixed by the displayed coordinate model.
