# Depth of a module over a local ring

Let $(R, \mathfrak m)$ be a local ring and $M$ an $R$-module. The *depth* of $M$ is the
[$\mathfrak m$-depth](ideal-depth.md) of $M$:

$$
\operatorname{depth} M = \sup\{n \in \mathbb N_{\infty} :
\operatorname{Ext}^i_R(R/\mathfrak m, M) = 0 \text{ for all } i < n\}
\in \{0, 1, \ldots, \infty\}.
$$

As for the $\mathfrak m$-depth, $M$ lies in a universe in which $R$ is small.

## Remarks

- For $R$ Noetherian and $M$ nonzero and finitely generated the depth is the supremum of the lengths of
  $M$-regular sequences in $\mathfrak m$ ([`IsLocalRing.depth_eq_sSup_length_isRegular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Depth/Basic.lean#L367 "IsLocalRing.depth_eq_sSup_length_isRegular")), which is how the
  cited source defines it.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72 (Depth), Definition 10.72.1, <https://stacks.math.columbia.edu/tag/00LI>.
