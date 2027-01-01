# Acyclicity of a nontrivial translation-invariant line bundle

Let $A$ be an abelian variety over an algebraically closed field $k$. Let $P$ be a line bundle on $A$ such that $t_a^*P\simeq P$ for every $a\in A(k)$ and $P\not\simeq\mathcal O_A$. Then $H^i(A,P)=0$ for every $i\ge0$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $P$
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^i(A,P)$
- Translation by $a$ is the map $x\mapsto x+a$.

## Proof depends on

- [Dual abelian variety](dual-abelian-variety.md), for the identity $m^*P\simeq P\boxtimes P$ with $m$ the addition map.
- Over a field the coherent Künneth formula identifies $H^n(A\times A,F\boxtimes G)$ with the direct sum of $H^i(A,F)\otimes H^j(A,G)$ for $i+j=n$, for line bundles $F,G$. Here $\boxtimes$ is the tensor product of the pullbacks by the two projections.
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), for finite-dimensional cohomology.
- [Global sections of a proper, geometrically reduced and geometrically connected scheme over a field](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/constant-global-sections-over-a-field.md), for $H^0(A,\mathcal O_A)=k$.
- A section of a line bundle nonzero at every closed point trivializes it.

## Expansion

Check the translation-invariance convention against the source. The automorphism $(x,y)\mapsto(x+y,y)$ identifies the cohomology of $m^*P$ with that of $P\boxtimes\mathcal O_A$. Compare the least nonvanishing degrees on the two sides of Künneth. In degree zero compare dimensions, then use translations to rule out a zero of a nonzero section.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), for the setting of the vanishing theorem.
