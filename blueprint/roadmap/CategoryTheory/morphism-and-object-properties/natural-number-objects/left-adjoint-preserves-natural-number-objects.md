# A terminal-preserving left adjoint preserves natural number objects

Let $\mathcal C,\mathcal D$ be categories with terminal objects, and let
$F:\mathcal C\to\mathcal D$ have a right adjoint. Suppose the canonical terminal
comparison $\tau:F1_{\mathcal C}\to1_{\mathcal D}$ is invertible.
If $(N,0,s)$ is a natural number object of $\mathcal C$, then

$$
\bigl(FN,\ F0\circ\tau^{-1}:1_{\mathcal D}\to FN,\ Fs:FN\to FN\bigr)
$$

is a natural number object of $\mathcal D$. The argument uses only the adjunction's
naturality and terminal preservation; it requires no topos, finite-product or
cartesian-closure hypothesis.

## Depends on

- [Natural number object](natural-number-object.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)
- [Terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §VI.1, argument (4)–(5), pp. 268–269: transposition of the universal recursion map
  under the adjunction. The argument's displayed constructions use only terminal
  objects and the adjunction; those are the hypotheses retained here.
