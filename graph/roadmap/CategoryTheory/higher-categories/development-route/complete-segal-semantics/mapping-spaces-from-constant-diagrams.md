# The maximal core represents derived maps out of constant diagrams

Let $n\ge0$ and let $\mathcal M_n$ be the category of functors $(\Delta^{\mathrm{op}})^n\to\mathbf{SSet}$ with the projective or the injective version of the [model structure for complete $n$-fold Segal spaces](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md); for $n=0$ it is the Kan–Quillen model structure on simplicial sets. For a simplicial set $K$ let $c_nK$ be the constant diagram with value $K$, and for a diagram $X$ let $e_nX=X_{0,\dots,0}$ be its value at $([0],\dots,[0])$.

Let $C$ be a fibrant object of $\mathcal M_n$, that is, a complete $n$-fold Segal space in this presentation. Then $\operatorname{Core}(C)=e_nC$ is a Kan complex, called the *maximal core* of $C$, and for every simplicial set $K$ the comparison map of derived mapping spaces

$$
\operatorname{RMap}_{\mathcal M_n}(c_nK,C)\longrightarrow\operatorname{RMap}_{\mathbf{SSet}}(K,\operatorname{Core}(C))
$$

induced by $c_n\dashv e_n$ is a weak equivalence, natural in $K$ and in $C$. In fact $c_nK$ is cofibrant, and the comparison is represented by the isomorphism of Kan complexes $\operatorname{Map}(c_nK,C)\cong\operatorname{Map}(K,\operatorname{Core}(C))$ given by evaluation at $([0],\dots,[0])$. For $n=0$ all these maps are identities.

The statement is about mapping spaces: it does not say that a functor object from $c_nK$ to $C$ has no noninvertible higher cells. For a diagram $X$ that is not fibrant in $\mathcal M_n$, it applies to a fibrant replacement of $X$, not to $X$ itself.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Kan complex](../../../../Topology/simplicial-homotopy-theory/kan-complex.md)
- [Constant diagrams and zero evaluation form a Quillen adjunction](zero-evaluation-is-right-quillen.md)
- [Derived mapping objects and stable invariants](../../../../Topology/homotopical-algebra/model-category-development/derived-mappings.md), for derived mapping spaces.
- [Mapping](../../../../Topology/simplicial-homotopy-theory/simplicial-derived-models/mapping.md), for the simplicial mapping spaces of simplicial sets.

## Proof depends on

- [Constant diagrams are left adjoint to evaluation at a terminal object](constant-diagrams-and-zero-evaluation.md)
- [Right Quillen functors preserve fibrant objects](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/preserves-fibrant-objects-2.md)
- [Left Quillen functors preserve cofibrant objects](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/preserves-cofibrant-objects-2.md)

## Expansion

A good expansion fixes the replacement functors that define the derived mapping spaces and checks that the comparison for replaced objects agrees with the strict isomorphism.

## Sources

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), Advances in Mathematics 307 (2017), 147–223, Definition A.1 and Lemma A.6 (not read; unverified), for derived mapping spaces in a localization only. The comparison is derived here.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://doi.org/10.2140/agt.2019.19.533), Algebraic & Geometric Topology 19 (2019), 533–655, §2.4.1–§2.4.2, Remark 2.15 and Lemma 2.16, pp. 558–559, and Example 3.9, pp. 568–569 (not read; unverified), for the underlying space of an $n$-fold Segal space only.
