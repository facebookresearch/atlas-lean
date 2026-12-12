# A fixed origin-constrained quadrant tiling problem is undecidable

Some fixed choice of colors and forbidden adjacent pairs makes origin-constrained infinite tiling undecidable when only the prescribed prefix is input.

**Theorem.** There are a finite set of colors $C$ and fixed forbidden-pair sets $H, V \subseteq C \times C$ such that no algorithm decides, from a finite nonempty sequence $c_0, \ldots, c_n$ in $C$, whether it has a solution to the [origin-constrained infinite tiling problem](fixed-origin-constrained-quadrant-tiling.md).

## Depends on

- [Origin-constrained infinite tiling of the quadrant](fixed-origin-constrained-quadrant-tiling.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Section 6, p. 229, where this fixed-system undecidability is stated and attributed to Börger, Grädel and Gurevich (1997).
