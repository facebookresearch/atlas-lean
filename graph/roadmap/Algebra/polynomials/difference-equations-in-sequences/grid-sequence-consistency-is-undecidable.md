# Consistency of equations over sequences indexed by the plane grid is undecidable

Over a field of characteristic zero, no algorithm decides whether a finite system of equations with two commuting shifts, with coefficients in a computable subfield, has a solution in sequences indexed by $\mathbb{Z}^2$, or by $\mathbb{N}^2$.

**Theorem (Pogudin–Scanlon–Wibmer).** Let $k$ be a field of characteristic zero, let $k_0 \subseteq k$ be a computable subfield, and let $M$ be $\mathbb{N}^2$ or $\mathbb{Z}^2$ (under addition). There is no algorithm that decides, given a finite set $F$ of $M$-polynomials in finitely many unknowns with coefficients in $k_0$, whether the system $F = 0$ has a solution in $k^M$.

Conventions: $k^M$ is the ring of sequences $(x_{i,j})$ indexed by $M$ with the shifts $\sigma^{(1,0)}$ and $\sigma^{(0,1)}$ (and their inverses for $\mathbb{Z}^2$), as in the linked definitions; the number of unknowns and the shifts that occur are part of the input.

## Depends on

- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)
- [Computable subfields](computable-subfields.md)
- [Field](../../rings-and-fields/field.md)
- [Predicates decidable by a single-tape Turing machine](../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Valid tilings of the plane as solutions of grid equations](tilings-as-solutions-of-grid-equations.md)
- [The tiling system is solvable over the quadrant exactly when it is solvable over the plane](tiling-system-over-the-quadrant-and-the-plane.md)

## Remarks

The source's claims beyond the statement above. For one-sided and two-sided sequences, $M = \mathbb{N}$ or $\mathbb{Z}$, the same question is undecidable when $k \subseteq \mathbb{R}$, by [a separate argument](difference-equations-in-real-sequences.md) (Theorem 3.6, p. 6), while for one-sided sequences $K^{\mathbb{N}}$ over an algebraically closed difference field $K$ the consistency of a finite system of difference equations is decidable, by an effective bound of Ovchinnikov, Pogudin and Scanlon that the source recalls (Section 1, p. 3).

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, Proposition 3.9 (Section 3.2, p. 7), proved in Section 4.4 (pp. 13–14) by reduction from the domino problem for $M = \mathbb{Z}^2$ and, for $M = \mathbb{N}^2$, with Lemma 4.10.
- Robert Berger, *The undecidability of the domino problem*, Memoirs of the American Mathematical Society 66 (1966), https://doi.org/10.1090/memo/0066, for the domino problem the proof reduces from, as cited in the paper above (not read; unverified).
- Alexey Ovchinnikov, Gleb Pogudin and Thomas Scanlon, *Effective difference elimination and Nullstellensatz*, Journal of the European Mathematical Society 22 (2020), no. 8, 2419–2452, https://doi.org/10.4171/JEMS/968, Theorem 3.4, for the decidable case, as recalled in the paper above (not read; unverified).
