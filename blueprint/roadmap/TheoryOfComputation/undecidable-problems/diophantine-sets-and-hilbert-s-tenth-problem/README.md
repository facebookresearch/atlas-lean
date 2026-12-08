# Hilbert's tenth problem: solvability of Diophantine equations

No Turing machine decides, for every polynomial $f \in \mathbb{Z}[x_1, \dots, x_n]$ in any number $n \ge 1$ of unknowns, given by its integer coefficients, whether the equation $f(x_1, \dots, x_n) = 0$ has a solution in integers. The same holds for solutions in natural numbers.

Hilbert asked for the opposite: given a Diophantine equation with any number of unknowns and with integer coefficients, to devise a process that determines in a finite number of operations whether the equation is solvable in integers (Problem 10, p. 458). The notion of an algorithm had no definition in 1900. Reading "process" as a Turing machine is the standard modern reading, and with it the answer is that there is no such process.

## Idea

A set of natural numbers is Diophantine when it is the set of values of a parameter for which some polynomial equation with integer coefficients has a solution in natural numbers. Such a set is recursively enumerable: one can search through all candidate solutions. The theorem of Davis, Putnam, Robinson and Matiyasevich says that the converse holds, so the Diophantine sets are exactly the recursively enumerable ones. Since some recursively enumerable set is not decidable, such as the halting set, no algorithm can decide solvability.

The proof shows that more and more relations are Diophantine. The first steps are formal and hold over any commutative ring: zero sets of polynomials are Diophantine, and Diophantine sets are closed under intersections, under images and preimages by polynomial maps and under projections, and also under unions when the ring has no zero divisors. Over a formally real ring, such as $\mathbb{Z}$ or $\mathbb{Q}$, a system of equations can be replaced by a single one, the sum of the squares. Davis, Putnam and Robinson proved in 1961 that every recursively enumerable set is defined by an equation in which exponents may be unknowns. Matiyasevich completed the proof in 1970 by showing that exponentiation itself is Diophantine. He used the Fibonacci numbers for this; later proofs use the solutions of a Pell equation, which grow exponentially. One consequence is a single polynomial whose positive values at natural numbers are exactly the prime numbers. The number of unknowns can be bounded: undecidability already holds for equations with [eleven unknowns in $\mathbb{Z}$](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z-with-eleven-unknowns.md) and with [nine unknowns in $\mathbb{N}$](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md).

## Statements

- [Hilbert's tenth problem over the integers is undecidable](hilbert-s-tenth-problem-over-the-integers-is-undecidable.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](dprm-theorem.md): the theorem behind the answer, that recursively enumerable sets are Diophantine
- [Hilbert's tenth problem over a ring](hilbert-s-tenth-problem-over-a-ring.md): the decision problem for a general ring
- [Coding of a ring by natural numbers](coding.md)
- [Computable presentation of a ring](computable-presentation.md)
- [Computable conversion of codings](converts-to.md)
- [Element coded under the restriction of a coding](restrict-val.md)
- [Restriction of a coding to a subring](restrict.md)
- [Inputs of Hilbert's tenth problem](h10-input.md)
- [The polynomial of an input](poly.md)
- [Instances of Hilbert's tenth problem](is-instance.md)
- [Yes-instances of Hilbert's tenth problem](is-yes.md)
- [Hilbert's tenth problem over a computably presented ring](hilbert-tenth-decidable-over.md)
- [Hilbert's tenth problem over a ring of algebraic numbers](hilbert-tenth-decidable-algebraic.md)
- [Hilbert's tenth problem over a ring does not depend on the coding](hilbert-tenth-decidable-congr.md)
- [Hilbert's tenth problem over a ring of algebraic numbers does not depend on the presentation](hilbert-tenth-decidable-algebraic-congr.md)
- [Diophantine sets](is-diophantine.md): Diophantine subsets of powers of a ring
- [Diophantine subsets of a ring](is-diophantine-set.md): the case of subsets of the ring itself
- [The whole space is Diophantine](is-diophantine-univ.md): a first example
- [The empty set is Diophantine](is-diophantine-empty.md): a second example
- [Diophantine sets with finitely many auxiliary variables of any type](is-diophantine-of-finite.md): the auxiliary unknowns and the equations may be indexed by any finite types
- [Unfolding a Diophantine set into a finite family](exists-family.md): the converse
- [Zero sets of finitely many polynomials are Diophantine](is-diophantine-set-of-forall-eval-eq-zer.md): no auxiliary unknown is needed
- [The zero set of one polynomial is Diophantine](is-diophantine-set-of-eval-eq-zero.md): the case of one equation
- [Intersections of Diophantine sets are Diophantine](inter.md): the two systems are put together
- [Unions of Diophantine sets are Diophantine over a ring without zero divisors](union.md): the equations of the two systems are multiplied in pairs
- [Preimages of Diophantine sets under polynomial maps are Diophantine](preimage-eval.md): polynomials are substituted for the unknowns
- [Preimages of Diophantine sets under coordinate maps are Diophantine](comp.md): coordinates may be permuted, repeated and dropped
- [Images of Diophantine sets under polynomial maps are Diophantine](image-eval.md): the point of the set becomes a block of auxiliary unknowns
- [Projections of Diophantine sets are Diophantine](exists-proj.md): some coordinates become auxiliary unknowns
- [Elements with an inverse in a Diophantine set form a Diophantine set](is-diophantine-set-compl-set-of-not-exis.md): so the elements with no inverse there are defined by a universal formula
- [One polynomial suffices over a formally real ring](iff-single.md): a system is replaced by the sum of the squares of its polynomials
- [Nonzeroness of a coordinate is Diophantine over a field](is-diophantine-set-of-ne-zero.md): $x \ne 0$ exactly when $x y = 1$ has a solution
- [Single-fold Diophantine representations](single-fold-diophantine-representation.md): representations in which the witness is unique

## In Mathlib

- [Diophantine sets of tuples of natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Dioph.lean#L264 "Dioph")
- [Matiyasevich's Diophantine description of the solutions of a Pell equation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/PellMatiyasevic.lean#L724 "Pell.matiyasevic")
- [Exponentiation is Diophantine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Dioph.lean#L686 "Dioph.pow_dioph")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 10, p. 458. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- M. Davis, H. Putnam and J. Robinson, *The decision problem for exponential Diophantine equations*, Ann. of Math. 74 (1961), 425–436.
- Yu. V. Matiyasevich, *Enumerable sets are Diophantine*, Dokl. Akad. Nauk SSSR 191 (1970), 279–282; English translation in Soviet Math. Dokl. 11 (1970), 354–358.
- M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), 233–269.
- J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, for nine unknowns in $\mathbb{N}$, as the page on nine unknowns cites it, and Z.-W. Sun, *Further results on Hilbert's Tenth Problem*, Sci. China Math. 64 (2021), 281–306, for eleven unknowns in $\mathbb{Z}$ (abstract read in arXiv:1704.03504v7).
- M. Davis, Yu. Matijasevič and J. Robinson, *Hilbert's tenth problem: Diophantine equations: positive aspects of a negative solution*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 323–378.
