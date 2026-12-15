# Cyclic covers have quotient singularities

Let $k$ be an algebraically closed field.

1. **Lemma.** Let $X$ be a quasi-projective nonsingular variety over $k$, $Y$ a normal variety and
   $\pi \colon Y \to X$ a finite separable cover whose ramification divisor $D = \sum_{j=1}^m D_j =
   \Delta(Y/X)$ in $X$ is a normal crossing divisor. Assume that for every $j$ and every component
   $B^i_j$ of $\pi^{-1}(D_j)$ the ramification index $e(B^i_j)$ is prime to the characteristic of
   $k$. Then $Y$ has at most quotient singularities: every point $y \in Y$ has a neighbourhood of
   the form $T / G$ with $T$ nonsingular and $G$ a finite group acting on $T$.
2. In particular, let $X$ be quasi-projective and nonsingular, $\mathcal{L}$ an invertible sheaf,
   $N \ge 1$ an integer prime to the characteristic of $k$ and $D$ an effective normal crossing
   divisor with $\mathcal{L}^N = \mathcal{O}_X(D)$. Then the
   [cyclic cover obtained by taking the N-th root](normalized-cyclic-covers.md) of a section of
   $\mathcal{L}^N$ with zero divisor $D$ has at most quotient singularities.

## Depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cyclic cover in item 2
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  the normal crossing ramification divisor

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the successive cyclic covers taking
  the $n_j$-th roots of the $D_j$, with $n_j$ the least common multiple of the ramification indices
  over $D_j$
- [Ramification of cyclic covers](ramification-of-cyclic-covers.md), for the nonsingularity of
  these covers and the ramification indices of their pull-backs

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): the paragraph before Lemma 3.24 and Lemma 3.24 with its
  proof, pp. 34–35.
