# Codiscrete fiberings realize epimorphisms

Let $p:\mathcal E\to\mathcal S$ be a local essential geometric morphism of elementary
toposes. The canonical transformation $\theta:p_*\to p_!$ defines a functor
$\Theta:\mathcal E\to\mathcal S^{\to}$, sending $X$ to $\theta_X$ and a morphism to
its naturality square.

The codiscrete-fibering functor $\Phi:\mathcal S^{\to}\to\mathcal E$ is right adjoint to
$\Theta$. For $f:A\to B$, its counit $\kappa_f:\Theta\Phi(f)\to f$ is the square with
horizontal components

$$
a_f=\epsilon_A\circ p_*f_0:p_*\Phi(f)\longrightarrow A,
\qquad b_f=\tau_B\circ p_!f_1:p_!\Phi(f)\longrightarrow B,
$$

where $\epsilon:p_*p^!\to1$ and $\tau:p_!p^*\to1$ are invertible counits.
The map $a_f$ is invertible and $b_f\theta_{\Phi(f)}=fa_f$.

Stable Connected Codiscreteness holds if and only if every $\kappa_f$ is monic in the
arrow category; equivalently every $b_f$ is monic. If SCC holds and $f$ is epic,
$\kappa_f$ is an isomorphism. Thus every epimorphism of the base is isomorphic, as an
arrow, to a points-to-pieces map $\theta_X$.

No Nullstellensatz, finite-product preservation by $p_!$, or Continuity hypothesis is
needed for these conclusions.

## Depends on

- [Codiscrete fiberings](codiscrete-fibering.md)
- [Connected, explicit and stable codiscreteness](connected-codiscreteness.md)
- [Canonical points-to-pieces transformation](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/points-to-pieces-transformation.md)
- [Essential and locally connected geometric morphisms](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Lemmas 8.2–8.4, Proposition 8.5 and Lemma 8.6.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
