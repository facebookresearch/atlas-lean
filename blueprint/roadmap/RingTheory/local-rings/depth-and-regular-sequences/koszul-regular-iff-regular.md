# In a Noetherian local ring, regular sequences are the Koszul-regular sequences

Let $(R, \mathfrak m)$ be a Noetherian local ring, $M$ a nonzero finitely generated $R$-module and
$f_1, \ldots, f_r \in \mathfrak m$. The following are equivalent:

1. $f_1, \ldots, f_r$ is an $M$-[regular sequence](../regular-sequence.md);
2. $f_1, \ldots, f_r$ is $M$-Koszul-regular: the homology
   $H_i\big(K_\bullet(f_1, \ldots, f_r) \otimes_R M\big)$ of the
   [Koszul complex](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes-of-finite-families/family-complex.md)
   with coefficients in $M$ vanishes for all $i \ne 0$;
3. $H_1\big(K_\bullet(f_1, \ldots, f_r) \otimes_R M\big) = 0$.

In particular, over a Noetherian local ring a sequence in $\mathfrak m$ is regular if and only if
its Koszul complex is a free resolution of $R/(f_1, \ldots, f_r)$. The implication from (1) to
(2) holds over any ring; the converse needs the local and finiteness hypotheses.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Noetherian rings; local rings. It also links, under Proof depends on, the results its proof uses that have no page of their own: that an $M$-$H_1$-regular sequence is $M$-quasi-regular (Stacks Lemma 15.31.6); that a quasi-regular sequence in the maximal ideal of a Noetherian local ring on a finitely generated module is regular (Stacks Section 10.69, Quasi-regular sequences).

## Depends on

- [Regular sequence on a module](../regular-sequence.md)
- [Family Complex](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes-of-finite-families/family-complex.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Proof depends on

- [Family Complex homology is Zero of is Weakly Regular](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/positive-degree-exactness-of-weakly-regular-kosz/family-complex-homology-is-zero-of-is-we.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.31 (Koszul regular sequences), Definition 15.31.1 and
  Lemmas 15.31.2 and 15.31.7, <https://stacks.math.columbia.edu/tag/062D>.
- The Stacks Project, version a04446e (28 July 2026), Section 15.29 (The Koszul complex), Definition 15.29.2, <https://stacks.math.columbia.edu/tag/0621>.
