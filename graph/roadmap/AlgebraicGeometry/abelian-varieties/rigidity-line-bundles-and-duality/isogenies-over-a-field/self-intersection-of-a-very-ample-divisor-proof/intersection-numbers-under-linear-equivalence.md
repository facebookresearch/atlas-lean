# Intersection numbers of divisors are invariant under linear equivalence

Let $V$ be an irreducible nonsingular [variety](../../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
of dimension $n$ over a perfect field $k$. A divisor on $V$ is a finite formal sum of prime divisors,
the irreducible closed subvarieties of codimension $1$, and $D \sim D'$ means that $D - D'$ is the
divisor of a nonzero rational function.

1. Effective divisors $D_1, \ldots, D_n$ on $V$ intersect properly at a point $P$ of
   $|D_1| \cap \ldots \cap |D_n|$ if $P$ is an isolated point of this intersection; then
   $(D_1 \cdot \ldots \cdot D_n)_P = \dim_k \mathcal{O}_P / (f_1, \ldots, f_n)$, which is finite, where
   $f_i$ is a local equation for $D_i$ near $P$. They intersect properly if they do so at every point
   of $|D_1| \cap \ldots \cap |D_n|$, that is, if this set is finite, and then
   $(D_1 \cdot \ldots \cdot D_n)$ is the sum of the $(D_1 \cdot \ldots \cdot D_n)_P$ over its points.
2. If $(D_1 \cdot \ldots \cdot D_{n-1} \cdot D_n)_P$ and $(D_1 \cdot \ldots \cdot D_{n-1} \cdot D)_P$
   are defined, then so is $(D_1 \cdot \ldots \cdot D_{n-1} \cdot (D_n + D))_P$, and it is their sum.
   Since every divisor is the difference of two effective divisors, the intersection numbers of 1
   extend to all divisors that intersect properly, not just effective ones.
3. Let $V$ be complete. If $D_n \sim D_n'$, then
   $(D_1 \cdot \ldots \cdot D_n) = (D_1 \cdot \ldots \cdot D_{n-1} \cdot D_n')$, when both sides are
   defined.
4. Let $V$ be complete. In Milne's words, "We can use the last two lemmas to define
   (D₁ · … · Dₙ) for any divisors on a complete nonsingular variety V: choose D′₁, …, D′ₙ as in the
   lemma, and set (D₁ · … · Dₙ) = (D′₁ · … · D′ₙ)"; the last two lemmas are 3 and his Lemma 12.8.
   So, if divisors $D_1' \sim D_1, \ldots, D_n' \sim D_n$ intersect properly,
   $(D_1 \cdot \ldots \cdot D_n)$ is computed as $(D_1' \cdot \ldots \cdot D_n')$. This item does not
   assert that such $D_i'$ exist.

Milne's proof of 3: by additivity it suffices to show that the number vanishes when $D_n$ is principal.
For $n = 1$ this says that a rational function has as many zeros as poles, counted with multiplicities;
for $n = 2$, additivity reduces to $D_1$ a curve, and the number is the degree of the pull-back of $D_2$
to the normalization of $D_1$, which is principal. For the general case, which he reduces to this one
"with some difficulty", and for Lemma 12.8, Milne refers to another text. As printed, Lemma 12.8 does
not say that the $D_i'$ are linearly equivalent to the $D_i$; the definition that follows it needs this
for Lemma 12.7 to apply. The printed sentence that extends the intersection numbers to divisors that
are not effective cites Lemma 12.1, a remark on projective normality; the extension needs the
additivity of Lemma 12.6.

## Depends on

- [Geometrically reduced variety over a field](../../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md), for varieties over $k$

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Algebraic Geometry*, course notes, Version 5.10, March 19, 2008,
  <https://www.jmilne.org/math/CourseNotes/AG510.pdf>: Chapter 12, p. 181 ("Assume now that V is normal
  and irreducible"); p. 182 ("two divisors are said to be linearly equivalent, denoted D ∼ D′, if they
  differ by a principal divisor"; "Fix a nonsingular variety V of dimension n over a field k, assumed to
  be perfect"); pp. 182–183 ("We say that D₁, …, Dₙ intersect properly at P ∈ |D₁| ∩ … ∩ |Dₙ| if P is
  an isolated point of the intersection. In this case, we define (D₁ · … · Dₙ)_P = dim_k 𝒪_P/(f₁, …, fₙ)
  where fᵢ is a local equation for Dᵢ near P. The hypothesis on P implies that this is finite");
  p. 183 ("We say that D₁, …, Dₙ intersect properly if they do so at every point of intersection of
  their supports; equivalently, if |D₁| ∩ … ∩ |Dₙ| is a finite set"), and Lemma 12.6 ("Let D₁, …, Dₙ, D
  be divisors on V. If (D₁ · … · Dₙ)_P and (D₁ · … · D)_P are both defined, then so also is
  (D₁ · … · Dₙ + D)_P; and (D₁ · … · Dₙ + D)_P = (D₁ · … · Dₙ)_P + (D₁ · … · D)_P"); p. 184 ("Since every
  divisor is the difference of two effective divisors, Lemma 12.1 allows us to extend the definition of
  (D₁ · … · Dₙ) to all divisors intersecting properly (not just effective divisors)"), Lemma 12.7
  ("Assume V is complete. If Dₙ ∼ D′ₙ, then (D₁ · … · Dₙ) = (D₁ · … · D′ₙ)") and its proof, Lemma 12.8
  ("For any n divisors D₁, …, Dₙ on an n-dimensional variety, there exists n divisors D′₁, …, D′ₙ
  intersect properly"), and "We can use the last two lemmas to define (D₁ · … · Dₙ) for any divisors on
  a complete nonsingular variety V: choose D′₁, …, D′ₙ as in the lemma, and set
  (D₁ · … · Dₙ) = (D′₁ · … · D′ₙ)".
- J. S. Milne, *Abelian Varieties*, course notes, Version 2.0, March 16, 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 7.2, p. 33
  ("Therefore, in forming (D · … · D) we can replace D with any hyperplane section of A").
