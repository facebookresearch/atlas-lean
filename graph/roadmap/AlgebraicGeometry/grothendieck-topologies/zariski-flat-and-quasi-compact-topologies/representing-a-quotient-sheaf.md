# A scheme representing a quotient sheaf

Let $S$ be a scheme, $U$ a scheme over $S$ and $j = (t, s) \colon R \to U \times_S U$ a pre-relation
on $U$ over $S$, with $U$, $R$ and $S$ objects of a big fppf site, and let $U/R$ be its
[quotient sheaf](quotient-sheaf-of-a-pre-relation.md) in the fppf topology. Let $M$ be a scheme over
$S$ in the site and $\pi \colon U \to M$ a morphism over $S$ such that

1. $\pi$ equalizes $s$ and $t$, that is, $\pi \circ s = \pi \circ t$;
2. $\pi$ induces a surjection $h_U \to h_M$ of fppf sheaves; and
3. the morphism $(t, s) \colon R \to U \times_M U$ induces a surjection
   $h_R \to h_{U \times_M U}$ of fppf sheaves.

Then $M$ represents the quotient sheaf $U/R$: the map $U/R \to h_M$ induced by $\pi$ is an
isomorphism.

The source proves it as follows: condition 1 makes $h_U \to h_M$ factor through $U/R$, condition 2
makes $U/R \to h_M$ surjective and condition 3 makes it injective.

## Remarks

The source's claims beyond the statement above. The Stacks Project, the sentence before Lemma 39.20.3
(Tag 03C5): the lemma applies, for example, in the fppf topology when $\pi$ is flat, of finite
presentation and surjective, and $R \cong U \times_M U$.

## Depends on

- [Quotient sheaf of a pre-relation](quotient-sheaf-of-a-pre-relation.md), for $U/R$
- [Represented](../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/etale-space-presentations/represented.md), for the fppf sheaves $h_U$, $h_M$, $h_R$ and $h_{U \times_M U}$

## Proof depends on

- [Quotient sheaf of a pre-relation](quotient-sheaf-of-a-pre-relation.md), for $U/R$ as the
  coequalizer of $h_R \rightrightarrows h_U$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu/tag/02VE>, read on 13 December 2026:
  Section 39.20, Lemma 39.20.3 (Tag 03C5) and its proof, stated there for the Zariski, étale,
  smooth, syntomic and fppf topologies, and the sentence before it.
