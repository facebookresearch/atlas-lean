# Cyclic covers have quotient singularities

Let $k$ be an algebraically closed field.

1. **Lemma.** Let $X$ be a quasi-projective nonsingular variety over $k$ and $\pi \colon Y \to X$ a
   finite separable morphism from a normal variety $Y$, with ramification divisor $D =
   \sum_{j=1}^m D_j = \Delta(Y/X)$ in $X$. Suppose that $D$ has normal crossings and that the
   characteristic of $k$ divides none of the ramification indices $e(B^i_j)$, where $B^i_j$ runs
   over the components of $\pi^{-1}(D_j)$, and every residue field extension $k(B^i_j)/k(D_j)$ is
   separable. Then $Y$ has only quotient singularities: locally around each of its points, $Y$ is
   the quotient $T / G$ of a nonsingular variety $T$ by an action of a finite group $G$.
2. As a special case, if $X$ is quasi-projective and nonsingular, $\mathcal{L}$ is an invertible
   sheaf, $N \ge 1$ is an integer prime to the characteristic of $k$ and $D$ is an effective normal
   crossing divisor with $\mathcal{L}^N = \mathcal{O}_X(D)$, then the
   [cyclic cover defined by the N-th root](normalized-cyclic-covers.md) of a section of
   $\mathcal{L}^N$ with zero divisor $D$ has only quotient singularities.

## Depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cyclic cover in item 2
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  the normal crossing ramification divisor

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the tower of cyclic covers
  extracting $n_j$-th roots of the $D_j$, with $n_j$ the least common multiple of the ramification
  indices over $D_j$
- [Ramification of cyclic covers](ramification-of-cyclic-covers.md), for the nonsingularity of
  these covers and the ramification indices of their pull-backs

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): the paragraph before Lemma 3.24 and Lemma 3.24 with its
  proof, pp. 34–35.
