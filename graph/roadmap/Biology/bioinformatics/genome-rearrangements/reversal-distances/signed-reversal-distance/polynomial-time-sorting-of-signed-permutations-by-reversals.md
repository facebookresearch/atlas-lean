# Polynomial-time sorting of signed permutations by reversals

Given a signed permutation $\pi$ of $\{1, \dots, n\}$, a minimum sequence of signed
reversals sorting $\pi$ to the signed identity can be computed in polynomial time
($O(n^4)$ in the original Hannenhalli–Pevzner algorithm).

## Depends on

- [Signed permutation of 1, …, n](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/svalid.md)
- [Signed reversal of the block of positions i to j of a list](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/srev-block.md)
- [Sorting a list by exactly k signed reversals](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/ssortable-in.md)
- [Signed reversal distance of a signed permutation](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/sdist.md)
- [Polynomial-time computability under given encodings](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md)

## Proof depends on

- [Signed reversals inside the list preserve signed permutations](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/srev-block-valid.md)
- [Signed reversal distance is 0 exactly for the identity](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/sdist-eq-zero-iff.md)
- [On signed permutations, doubling turns signed into unsigned reversals](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/dbl-srev-block.md)
- [For signed permutations, signed breakpoints equal doubled breakpoints](../../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/sbreaks-eq-ubreaks-dbl-of-valid.md)
- [Framed unsigned image](image.md)
- [Alternating step in the breakpoint graph](cycle-step.md)
- [Number of nontrivial alternating cycles](cycles.md)
- [Orientation of a gray edge](is-oriented.md)
- [Component of a gray edge in the overlap graph](component.md)
- [Number of hurdles](hurdles.md)
- [Superhurdles](is-superhurdle.md)
- [Fortresses](is-fortress.md)
- [Hannenhalli–Pevzner signed reversal distance formula](sdist-eq.md)

## Expansion

The remaining prerequisites for `Reversal_Sort` are:

- The specification of generalized sorting by reversals and paddings, and of `Reversal_Sort`.
- Existence of a safe padding for a long cycle and of a safe reversal in an oriented
  component of a simple permutation.
- Safe merges for a positive even number of hurdles and safe cuts of simple hurdles in
  the odd case.
- Correctness of superhurdle merges in a fortress, distinguishing the case of three
  hurdles from the case of more than three.
- Optimality of the reversal count in the generalized sorting and its realization on the
  original permutation with exactly the same number of reversals.
- The bound of $4n$ iterations and the $O(n^3)$ bound on the cost of an iteration, including
  the search for a safe reversal in an oriented component.
- Encodings of signed permutations and reversal sequences and a polynomial running-time
  bound for the encoded computation.

## Sources

- S. Hannenhalli and P. A. Pevzner, Transforming cabbage into turnip: polynomial algorithm
  for sorting signed permutations by reversals, J. ACM 46 (1999), 1–27, Section 8 (algorithm
  Reversal_Sort and Theorem 6), Theorems 2, 4 and 5, Lemmas 9, 15, 18 and 19.
- Algorithms for Molecular Biology lecture 11 notes: An Algorithm for Sorting Signed
  Permutations by Reversals - Introduction — R. Shamir, Tel Aviv University (scribe notes,
  1998). <https://www.cs.tau.ac.il/~rshamir/algmb/98/scribe/html/lec11/node8.html>
