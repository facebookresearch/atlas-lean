# Undecidability of structural subtyping with only variant records

Consider finite signatures of recursively defined type constructors with only variant-record bodies, interpreted coinductively. Ordinary records are not available. There is no algorithm that halts on every such signature and pair of closed named types $\tau,\sigma$ over it and decides correctly whether $\tau\leq\sigma$ in structural subtyping.

## Depends on

- [Coinductive structural subtyping](structural-subtyping.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of simulation for deterministic normed BPA](simulation-undecidable.md)
- [Simulation is preserved by the variant encoding](variant-correspondence.md)

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, remark after Corollary 2.4 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
