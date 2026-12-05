# Points-to-pieces and codiscrete-fibering adjunction

Let $p:\mathcal E\to\mathcal S$ be a local essential geometric morphism of elementary
toposes. Let $\Theta:\mathcal E\to\mathcal S^{\to}$ send $X$ to the canonical
$\theta_X:p_*X\to p_!X$ and each morphism to its naturality square.
The **points-to-pieces/codiscrete-fibering adjunction** is the canonical
$\Theta\dashv\Phi$, with $\Phi$ the codiscrete-fibering functor.

At $f:A\to B$, its counit $\kappa_f:\Theta\Phi(f)\to f$ has horizontal components

$$
a_f=\epsilon_A\,p_*f_0:p_*\Phi(f)\to A,
\qquad b_f=\tau_B\,p_!f_1:p_!\Phi(f)\to B,
$$

where $\epsilon:p_*p^!\to1$ and $\tau:p_!p^*\to1$ are invertible counits.
They satisfy $b_f\theta_{\Phi(f)}=fa_f$. No SCC, Nullstellensatz, product preservation
or Continuity is required to construct the adjunction.

## Depends on

- [Codiscrete fiberings](../codiscrete-fibering.md)
- [Local geometric morphism](../../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Essential geometric morphism](../../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-geometric-morphism.md)
- [Canonical points-to-pieces transformation](../../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/points-to-pieces-transformation.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Lemma 8.4 and the construction immediately after its proof.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
