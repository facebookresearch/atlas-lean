# Slice adjoint string of a local essential morphism

Let $p:\mathcal E\to\mathcal S$ be a local essential geometric morphism of elementary
toposes. For $B\in\mathcal S$, its **slice adjoint string** is

$$
L_B\dashv F_B\dashv G_B\dashv R_B:
\mathcal E/p^*B\rightleftarrows\mathcal S/B.
$$

Here $F_B(a)=p^*a$, $G_B(x)=\alpha_B^{-1}p_*x$ using the invertible unit
$\alpha:1\to p_*p^*$, and $L_B(x)=\tau_Bp_!x$ using the invertible counit
$\tau:p_!p^*\to1$. The rightmost functor is
$R_B(f)=\bigl(\Phi(f)\xrightarrow{f_1}p^*B\bigr)$, the codiscrete fibering over $B$.
The inverse image $F_B$ and codiscrete functor $R_B$ are full and faithful.

This is local-essential slicing, not stable pre-cohesion: no product preservation,
Nullstellensatz, local connectedness or Continuity is assumed.

## Depends on

- [Local geometric morphism](../../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Essential geometric morphism](../../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-geometric-morphism.md)
- [Codiscrete fiberings](../codiscrete-fibering.md)
- [Adjoint quadruple](../../../../adjunctions-and-kan-extensions/adjoint-quadruple.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Lemmas 5.1–5.2 and 5.4–5.5, describing the slice adjoints and their full faithfulness.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
