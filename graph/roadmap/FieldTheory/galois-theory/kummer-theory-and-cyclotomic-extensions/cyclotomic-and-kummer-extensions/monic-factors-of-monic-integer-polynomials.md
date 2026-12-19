# Monic factors of a monic integer polynomial have integer coefficients

Let $f \in \mathbb{Z}[X]$ be a monic polynomial. If $g \in \mathbb{Q}[X]$ is monic and divides $f$ in
$\mathbb{Q}[X]$, then every coefficient of $g$ is an integer: $g \in \mathbb{Z}[X]$.

## Remarks

For an integrally closed domain and a divisor $g$ in its field of fractions, the [monic-dividend theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L77 "IsIntegrallyClosed.eq_map_mul_C_of_dvd") gives $g$ as a polynomial from the base multiplied by its leading coefficient. Here the base is the integers and that coefficient is $1$.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 1, section "Factoring polynomials", p. 12, Proposition 1.14 and its proof (the argument of Gauss's lemma).
- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, proofs of Theorems 2.5 and 5.2, pp. 4 and 9,
  which use this statement for factors of $T^n - 1$ and attribute it to Gauss's lemma.
