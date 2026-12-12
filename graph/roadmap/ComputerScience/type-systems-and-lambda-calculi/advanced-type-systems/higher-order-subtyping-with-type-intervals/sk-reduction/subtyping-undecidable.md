# Undecidability of declarative subtyping with type intervals

The declarative subtyping problem for $F^\omega_{\cdot\cdot}$ is undecidable. There is no algorithm that, given a context $\Gamma$, type expressions $A,B$, and a kind $J$, always halts and decides whether the judgment $\Gamma\vdash A\le B:J$ is derivable.

## Depends on

- [The calculus F-omega with type intervals](../f-omega-with-type-intervals.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of SK convertibility](sk-convertibility-undecidable.md)
- Computability on syntax codes of the map $(s,t)\mapsto(\Gamma_{\rm SK},E(s),E(t),*)$, where $E$ is the [recursive encoding of closed SK terms as types](term-encoding.md).
- [Subtyping of SK encodings characterizes convertibility](subtyping-iff-convertibility.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §6, p. 69:24, the undecidability conclusion and reduction of Theorem 6.1.
