# Binary Wang tileability of the square is undecidable

No algorithm decides, given a finite set $T$ of [binary Wang prototiles](binary-wang-tilings.md), whether the square binary tiling admits a matching assignment from $T$.

The inputs are coded by natural numbers. Write a code in binary: after an initial $1$, each field $n$ is written as $n$ ones followed by a zero. The first field is a count, and it is followed by that many five-tuples of fields, the names of the top, left, right, bottom left and bottom right color. The list stands for the set of its entries and may be empty. All other numbers, including $0$ and codes with incomplete or extra fields, are malformed. The theorem says that the set of the codes of those $T$ from which the square binary tiling admits a matching assignment is not decidable.

## Depends on

- [Binary Wang tilings](binary-wang-tilings.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality of rational piecewise-affine maps is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/domino-problem-on-groups/mortality-of-rational-piecewise-affine-maps-is-undecidable.md)
- [Binary Wang tiles that follow a rational piecewise affine map](binary-wang-tiles-that-follow-a-piecewise-affine-map.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Related results

- [Binary Wang tileability on the square and the half-plane](binary-wang-tileability-on-the-square-and-half-plane.md), by which the same holds for the half-plane binary tilings

## Expansion

The reduction from the mortality problem uses that the unit squares of an instance are closed and pairwise disjoint as closed squares. The page on the mortality of rational piecewise-affine maps does not say whether its squares are closed. So what remains is the undecidability of the existence of an immortal point for pairwise disjoint *closed* unit squares with integer corners, either by a statement of this convention on that page, after a comparison with its source, or by a page for this case. With it, the reduction gives the statement. The coding of the inputs is chosen here, and the statement still has to be compared with the places cited below.

## Sources

- David Eppstein, [*Computational Complexities of Folding*](https://arxiv.org/pdf/2410.07666v1), arXiv:2410.07666v1 (2024), §6.8, pp. 34–35, Lemma 24 and reference [39], attributes the result to Jarkko Kari, [*The Tiling Problem Revisited (Extended Abstract)*](https://doi.org/10.1007/978-3-540-74593-8_6), MCU 2007, LNCS 4664, pp. 72–79 (not read; unverified).
- The reduction from the mortality problem for closed squares is derived here from the results linked above.
