# Connected, explicit and stable codiscreteness

Let $p:\mathcal E\to\mathcal S$ be a geometric morphism of elementary toposes whose
adjunction extends to $p_!\dashv p^*\dashv p_*\dashv p^!$.

**Connected Codiscreteness (CC)** means that for every $A\in\mathcal S$ the unique morphism

$$
p_!p^!A\longrightarrow1
$$

is monic: the pieces of a codiscrete object are subterminal. This definition does not
assume full faithfulness of $p^*$ or $p^!$, product preservation by $p_!$, or the
Nullstellensatz. It does not require $p_!p^!A\cong1$ for every $A$, including $A=0$.

The **support** $\operatorname{supp}(A)\rightarrowtail1$ is the image of $A\to1$ in
$\mathcal S$. **Explicit Connected Codiscreteness (ECC)** means that, for every $A$,
$p_!p^!A\to1$ is isomorphic over $1$ to $\operatorname{supp}(A)\to1$.

If $p$ is local and essential, **Stable Connected Codiscreteness (SCC)** means that each
slice morphism $p/B:\mathcal E/p^*B\to\mathcal S/B$ satisfies CC. The codiscrete functor
in that slice is the fully faithful right adjoint described by codiscrete fiberings.
SCC does not by definition assume stable pre-cohesion, Continuity or the Nullstellensatz.

## Depends on

- [Geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Adjoint quadruple](../../../adjunctions-and-kan-extensions/adjoint-quadruple.md)
- [Local geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Essential and locally connected geometric morphisms](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Codiscrete fiberings](codiscrete-fibering.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Definitions 6.1, 7.1 and 8.1, with their section hypotheses; Lemma 5.4
  supplies the codiscrete functor in each slice.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
