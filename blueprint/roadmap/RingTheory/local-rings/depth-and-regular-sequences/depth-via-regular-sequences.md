# Depth is the length of a maximal regular sequence

Let $R$ be a Noetherian ring, $I \subseteq R$ an ideal and $M$ a finitely generated $R$-module
with $IM \ne M$. Then the [$I$-depth](ideal-depth.md) of $M$, defined by vanishing of
$\operatorname{Ext}^i_R(R/I, M)$, equals the supremum of the lengths of the
[$M$-regular sequences](../regular-sequence.md) contained in $I$. This is Rees's theorem.

Over a Noetherian local ring and for $M \ne 0$, the [depth](local-depth.md) of $M$ is the
supremum of the lengths of $M$-regular sequences in $\mathfrak m$
([`IsLocalRing.depth_eq_sSup_length_isRegular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Depth/Basic.lean#L367 "IsLocalRing.depth_eq_sSup_length_isRegular")).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72 (Depth), Definition 10.72.1, <https://stacks.math.columbia.edu/tag/00LI>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.11 (Depth), Lemma 47.11.1, <https://stacks.math.columbia.edu/tag/0AVZ>.
