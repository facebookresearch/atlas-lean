# Transport System

Transport of determinant modules of two-term presentations over a commutative ring $R$. A
presentation $P$ of an object $K$ of the derived category is a complex of finitely generated
projective $R$-modules in degrees $-1$ and $0$ with an isomorphism to $K$, and its determinant
module is $\operatorname{Hom}_R(\det P^{-1}, \det P^0)$. The data are: for every
degreewise-surjective quasi-isomorphism $f : P \to Q$ of presentations, an isomorphism of
determinant modules normalized by the determinant diagrams of the short exact sequences of $f$ in
degrees $-1$ and $0$ and of its acyclic kernel (`SurjectiveComparison`); and for all presentations
$P$ of $K$ and $Q$ of $L$ and every isomorphism $a : K \cong L$, an isomorphism
$\det P \cong \det Q$, the transport along $a$. They are subject to: every such $a$ is represented
by a span of degreewise-surjective quasi-isomorphisms of presentations; every determinant module is
invertible; for every such span, the transport along $a$ is the inverse of the comparison of its
left leg followed by the comparison of its right leg; and transport preserves composition. The
comparison is required only for quasi-isomorphisms (the binder `_hq` of `surjective`), because the
kernel of a degreewise-surjective map that is not a quasi-isomorphism is not acyclic. Transport
preserves identities (`TransportSystem.identity`) and homotopic maps have the same comparison
(`TransportSystem.homotopy_normalization`); both follow from the span normalization.
