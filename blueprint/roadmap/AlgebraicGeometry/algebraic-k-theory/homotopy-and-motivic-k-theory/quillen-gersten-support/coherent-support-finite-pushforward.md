# Finite pushforward preserves codimension on equal-dimensional schemes

Let $f\colon Y\to X$ be finite between pure $r$-dimensional schemes of finite
type over a field. The pushforward $f_*$ is exact on coherent sheaves and
sends $\mathcal M^p(Y)$ to $\mathcal M^p(X)$, where $\mathcal M^p$ denotes
coherent sheaves with support of codimension at least $p$.

## Proof sketch

On finite affine charts pushforward is restriction of scalars. It is exact
and preserves finite generation, since the source algebra is module-finite.
On these charts the support of the module after restriction of scalars is
the image of its support. For each irreducible component of the support, the
finite map to its image with reduced structure preserves dimension: on
coordinate rings it is an injective integral extension. As both ambient
schemes have pure dimension $r$ and are of finite type over a field, the
codimension bound is preserved.

## Depends on

- [Quillen G-theory of a noetherian scheme](../quillen-g-theory.md)

## Proof depends on

- [Support of a module](../../../../RingTheory/modules/module-support.md)
- [Injective integral maps preserve Krull dimension](../../../../RingTheory/local-rings/krull-dimension/ring-krull-dim-eq-of-integral-of-injecti.md)

## Sources

- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Theorem 5.11, proof: the finite pushforward along $\operatorname{Spec} R'_f	o\operatorname{Spec} R_f$ after Lemma 5.12, p. 134 (PDF p. 50).
