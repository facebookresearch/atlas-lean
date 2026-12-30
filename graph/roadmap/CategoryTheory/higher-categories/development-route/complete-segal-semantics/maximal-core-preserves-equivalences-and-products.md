# The maximal core preserves equivalences and products

Let $n\ge0$ and let $\mathcal M_n$ be the category of functors $(\Delta^{\mathrm{op}})^n\to\mathbf{SSet}$ with the projective or the injective version of the [model structure for complete $n$-fold Segal spaces](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md); for $n=0$ it is the Kan–Quillen model structure on simplicial sets. For a simplicial set $K$ let $c_nK$ be the constant diagram with value $K$, and for a diagram $X$ let $e_nX=X_{0,\dots,0}$ be its value at $([0],\dots,[0])$. For a fibrant object $C$ of $\mathcal M_n$ write $\operatorname{Core}(C)=e_nC$ for its [maximal core](mapping-spaces-from-constant-diagrams.md).

- If $f:C\to C'$ is a weak equivalence of $\mathcal M_n$ between fibrant objects, then $\operatorname{Core}(f):\operatorname{Core}(C)\to\operatorname{Core}(C')$ is a homotopy equivalence of Kan complexes.
- If $(C_i)_{i\in I}$ is a small family of fibrant objects, then $\prod_iC_i$ is fibrant and the projections give an isomorphism $\operatorname{Core}\bigl(\prod_iC_i\bigr)\cong\prod_i\operatorname{Core}(C_i)$. For $I=\varnothing$ this says that the core of the terminal diagram is a point.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [The maximal core represents derived maps out of constant diagrams](mapping-spaces-from-constant-diagrams.md)

## Proof depends on

- [Constant diagrams and zero evaluation form a Quillen adjunction](zero-evaluation-is-right-quillen.md)
- [Right Quillen functors preserve weak equivalences between fibrant objects](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/map-weak-equivalence-of-fibrant.md)

## Expansion

A good expansion deduces the first item from [Right Quillen functors preserve weak equivalences between fibrant objects](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/map-weak-equivalence-of-fibrant.md), and the second from the fact that limits of diagrams are computed objectwise.

## Sources

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), Advances in Mathematics 307 (2017), 147–223, Example A.10 (not read; unverified), for the model structure only. The two assertions are derived here.
