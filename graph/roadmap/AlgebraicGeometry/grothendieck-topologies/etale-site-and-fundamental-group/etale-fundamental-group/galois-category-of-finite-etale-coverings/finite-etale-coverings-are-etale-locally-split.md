# Finite étale coverings are étale-locally split

Let $f \colon Y \to X$ be a finite étale morphism of schemes and $x \in X$. There are an étale
neighbourhood $(U, u) \to (X, x)$ and a decomposition $Y \times_X U = V_1 \sqcup \dots \sqcup V_n$
into finitely many open and closed subschemes such that each $V_j \to U$ is an isomorphism. In
particular, the base change of $Y$ to a member of a suitable étale covering of $X$ is a finite
disjoint union of copies of that member.

## Expansion

This node is still to be broken down. A good expansion states and links, following the proof of
Lemma 41.18.3 (Tag 04HN):

- that a finite unramified morphism is, étale-locally on the target near a point, a finite disjoint
  union of closed immersions (the Stacks Project, Lemma 41.17.3, Tag 04HJ), applied to $f$, which is
  unramified as it is étale;
- that each of these closed immersions $V_j \to U$, being also étale, is an open immersion near the
  points over $u$, as in the proof of Lemma 41.18.1 (Tag 04HL), so that after shrinking $U$ to the
  intersection of their images each $V_j \to U$ is an isomorphism;
- that a finite étale morphism is finite, flat and locally of finite presentation, hence finite
  locally free (Lemma 29.49.2, Tag 02KB), so that the number of pieces is the degree of $f$, a
  locally constant function on the target.

## Depends on

- [Étale morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for
  étale morphisms and étale neighbourhoods

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 41.18.3 (Tag 04HN) and its proof; Lemma 41.17.3 (Tag 04HJ); Lemma 41.18.1 (Tag 04HL);
  Lemma 29.49.2 (Tag 02KB).
