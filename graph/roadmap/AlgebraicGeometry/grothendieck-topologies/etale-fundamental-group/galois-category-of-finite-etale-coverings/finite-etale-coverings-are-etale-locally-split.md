# Finite étale coverings are étale-locally split

Let $f \colon Y \to X$ be a finite étale morphism of schemes and $x \in X$. There are an étale
neighbourhood $(U, u) \to (X, x)$ and a decomposition $Y \times_X U = V_1 \sqcup \dots \sqcup V_n$
into finitely many open and closed subschemes such that each $V_j \to U$ is an isomorphism. In
particular, the base change of $Y$ to a member of a suitable étale covering of $X$ is a finite
disjoint union of copies of that member.

As $f$ is étale it is unramified, so the finite unramified case gives an étale neighbourhood over
which $Y \times_X U$ is a finite disjoint union of closed immersions $V_j \to U$. Each $V_j \to U$
is also étale, hence an open immersion, and after shrinking $U$ to the intersection of their images
each $V_j \to U$ is an isomorphism.

## Depends on

- [Étale morphisms of schemes](../../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étale morphisms and étale neighbourhoods

## Proof depends on

- [Étale morphisms are the flat, formally unramified morphisms locally of finite presentation](../../../schemes-and-morphisms/etale-morphisms/etale-iff-flat-and-formally-unramified.md),
  for $f$ being unramified
- [Finite unramified morphisms are étale-locally disjoint unions of closed immersions](../../../schemes-and-morphisms/etale-morphisms/finite-unramified-morphisms-are-etale-locally-closed-immersions.md),
  applied to $f$
- [Closed immersions flat over the base of an étale map are open](../../../schemes-and-morphisms/closed-and-open-immersions/of-is-closed-immersion-of-flat-comp-of-e.md),
  for each closed immersion $V_j \to U$, which is étale

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 41.18.3 (Tag 04HN) and its proof; Lemma 41.17.3 (Tag 04HJ); Lemma 41.18.1 (Tag 04HL) and
  its proof.
