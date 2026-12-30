# Higher symmetric monoidal transformations with fixed boundaries

Fix symmetric monoidal complete $n$-fold Segal spaces $B,C$ with $n\ge1$. Write $M(B,D)=\operatorname{Map}^h_\otimes(B,D)$ for the derived space of strong symmetric monoidal functors to a target $D$. Use the same choice $a$ of strong, lax or oplax throughout a transformation diagram. Its space at an index $\mathbf k\in\mathbb N^n$ is

$$
\mathcal F^a_{\mathbf k}(B,C)=M(B,T^a_{\mathbf k}C),
$$

where the [three targets](gamma-transformation-targets.md) use, respectively, the internal functor object of a walking grid, the vertical block of the oplax square, or its horizontal block. Thus the mapping space is taken in the symmetric monoidal presentation even when the transformation is lax or oplax.

Write $(d)$ for $d$ ones followed by $n-d$ zeros, $0\le d\le n$. At $(0)$ the space is $M(B,C)$ up to equivalence. For specified points $F,G$ of $M(B,C)$ the space of transformations $F\Rightarrow G$ is the homotopy fibre

$$
\{(F,G)\}\times^h_{M(B,C)\times M(B,C)}\mathcal F^a_{(1)}(B,C).
$$

The map to the product is postcomposition with the source and target maps, in that order. These are evaluation at the two ends of the walking arrow for the strong choice, the vertical endpoints for lax, and the horizontal endpoints for oplax.

In the bicategorical case, write $\eta_x:F(x)\to G(x)$ for a component of a transformation $\eta$. For $b:x\to y$ the lax comparison goes from $G(b)\circ\eta_x$ to $\eta_y\circ F(b)$, the oplax comparison goes the other way, and the strong comparison is invertible. It is the comparison, not the component $\eta_x$, that strong naturality requires to be invertible.

For $1<d\le n$, a $d$-transformation is a strong symmetric monoidal functor from $B$ into $T^a_{(d)}C$. Restriction to its two $(d-1)$-faces gives the preceding transformations with their common lower boundaries. To fix parallel faces, work in the iterated hom object at those lower boundaries and take the homotopy fibre at the specified pair. The full simplicial diagram records compositions and identities. In the lax and oplax cases these diagrams are complete $n$-fold Segal spaces, natural contravariantly in $B$ and covariantly in $C$ (Corollary 6.9). The strong construction uses the strong targets of Remark 6.6, not an identification with either of those two categories.

The maximal groupoidal core of a complete transformation object is its all-zero space, the space of strong symmetric monoidal functors and their equivalences. It does not include arbitrary noninvertible transformations.

## Depends on

- [Strong symmetric monoidal functors of complete Segal models](gamma-strong-functors.md)
- [Symmetric monoidal targets for strong, lax and oplax transformations](gamma-transformation-targets.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [The hom object as an endpoint fibre](hom-objects-and-parallel-cells/endpoint-hom-fibre.md)
- [Parallel cells with a fixed boundary](hom-objects-and-parallel-cells/parallel-cell-boundaries.md)
- [Identities and composition in a Segal direction](hom-objects-and-parallel-cells/segal-cell-composition.md)
- [The maximal core represents derived maps out of constant diagrams](mapping-spaces-from-constant-diagrams.md)

## References

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/abs/1502.06526v3), *Advances in Mathematics* 307 (2017), 147–223. Author manuscript, §1 (pp. 3–5, directions and strong arrows), Definition 2.7 and following notation (p. 11), Definitions 5.14, 5.16 and 5.18, Example 5.17, Corollary 5.19 and Remark 5.20 (pp. 29–31), Proposition 6.5, Remark 6.6, Definitions 6.7–6.8, Corollary 6.9 and Definition 6.11 (pp. 32–33).
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), *Algebraic & Geometric Topology* 19 (2019), 533–655, §2.4.1 and Remark 2.15 (pp. 558–559) for the core of a complete object.
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, 129–280, Variant 2.4.3 and Notation 2.4.4 (p. 187) for the symmetric monoidal functor category and the core convention.
