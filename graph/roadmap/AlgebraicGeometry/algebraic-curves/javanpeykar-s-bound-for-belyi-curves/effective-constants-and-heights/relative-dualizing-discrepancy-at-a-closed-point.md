# Relative dualizing discrepancy at a closed point

Let $S=\operatorname{Spec}\mathcal O_K$ for a number field $K$. Let $f:V\to U$ be the blow-up of a regular arithmetic surface over $S$ at a closed point $z$ above $\mathfrak p\in S$, with exceptional divisor $E$. On the complement of $E$ the isomorphism with $U\setminus\{z\}$ identifies the relative dualizing line bundles. The resulting rational section of

$$
\omega_{V/S}\otimes (f^*\omega_{U/S})^{-1}
$$

has divisor exactly $E$. In particular its order at the generic point of $E$ is one even when $\kappa(z)\ne\kappa(\mathfrak p)$.

## Depends on

- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- The blow-up of the ideal $I_z$ is the relative Proj of the graded algebra of its powers. The inverse image of the centre is the effective Cartier divisor $E$, with $I_z\mathcal O_V=\mathcal O_V(-E)$.
- The relative dualizing sheaf for the flat regular surface over the regular base of dimension one is invertible. It restricts to the canonical bundle on the smooth generic fibre.

## Proof depends on

- The blow-up of a regular surface at a closed point is regular. The exceptional divisor is the projective line over $\kappa(z)$ and $\mathcal O_V(E)|_E\simeq\mathcal O_E(-1)$, by the graded ring of the maximal ideal of the regular local ring.
- Adjunction for a Cartier divisor identifies $(\omega_{V/S}\otimes\mathcal O_V(E))|_E$ with the dualizing bundle on $E$ up to a constant line from the base point. Indeed the dualizing sheaf of $E$ over $\kappa(\mathfrak p)$ differs from that over $\kappa(z)$ by the pullback of a one-dimensional $\kappa(z)$-space, and the normal line of the base point also pulls back to a constant line.
- The canonical bundle of the projective line has degree $-2$. The restriction to $E$ of a line bundle pulled back from $U$ is constant because $E$ maps to $z$.

## Expansion

Check the dualizing sheaf convention against the source. Write the divisor of the rational identification as $aE$, since the identification is regular and invertible off $E$. Take degrees on $E$ over its own constant field in adjunction. This gives $-a-1=-2$. Keep the identification on the complement, not just the abstract line bundle class.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra & Number Theory 8 (2014), 89–140, for the comparison of regular models.
