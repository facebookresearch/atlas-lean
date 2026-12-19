# Consistency of equations over sequences indexed by the plane grid is undecidable

Over a field of characteristic zero, no algorithm decides whether a finite system of equations with two commuting shifts, with coefficients in a computable subfield, has a solution in sequences indexed by $\mathbb{Z}^2$, or by $\mathbb{N}^2$.

**Theorem (Pogudin–Scanlon–Wibmer).** Let $k$ be a field of characteristic zero, let $k_0 \subseteq k$ be a computable subfield, and let $M$ be $\mathbb{N}^2$ or $\mathbb{Z}^2$ (under addition). There is no algorithm that decides, given a finite set $F$ of $M$-polynomials in finitely many unknowns with coefficients in $k_0$, whether the system $F = 0$ has a solution in $k^M$.

The source's proof encodes Berger's tiling problem: for a finite set of tiles it writes a system of $\mathbb{Z}^2$-polynomial equations whose solutions are exactly the tilings of the plane, and the same system has a solution over $\mathbb{N}^2$ exactly when it has one over $\mathbb{Z}^2$.

## Depends on

- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)
- [Computable subfields](computable-subfields.md)
- [Field](../../rings-and-fields/field.md)
- [Predicates decidable by a single-tape Turing machine](../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-decidable.md)

- [The tiling system has solutions over the quarter plane exactly when over the plane](tiling-system-has-solutions-over-n2-exactly-when-over-z2.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2: Proposition 3.9, proved in Section 4.4 (with Lemma 4.10 for $\mathbb{N}^2$).
- Robert Berger, *The undecidability of the domino problem*, Memoirs of the American Mathematical Society 66 (1966), https://doi.org/10.1090/memo/0066, for the tiling problem the proof reduces from, as cited in the paper above.
