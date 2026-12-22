# The small étale site is subcanonical

Let $X$ be a scheme.

1. The étale topology on the category of schemes is subcanonical: every representable presheaf
   $\operatorname{Hom}(-, T)$ is a sheaf.
2. The small étale topology on the category $X_{\mathrm{et}}$ of schemes étale over $X$ is
   subcanonical.
3. For every scheme $T$ over $X$, the presheaf $U \mapsto \operatorname{Hom}_X(U, T)$ on
   $X_{\mathrm{et}}$ is a sheaf; and for every scheme $T$, so is
   $U \mapsto \operatorname{Hom}(U, T)$.

The étale topology is coarser than the fpqc topology, which is subcanonical, so item 1 holds; the
small étale site carries the topology induced along the inclusion $X_{\mathrm{et}} \to (\mathrm{Sch}/X)$,
whose image is closed under the constructions the étale topology uses, which gives items 2 and 3.

## Depends on

- [Étale morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for the
  small étale site

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 35.13.7 (Tag 023Q), every representable functor on the category of schemes satisfies the
  sheaf condition for the fpqc topology; Lemma 59.15.8 (Tag 03O3), any representable presheaf on
  $\mathit{Sch}/S$ satisfies the sheaf condition for the fpqc topology; Section 34.4 (Tag 0214), the
  étale topology.
