# Structural subtyping with recursively defined type constructors is undecidable

**Theorem (DeYoung, Mordido, Pfenning and Das, Corollary 2.4).** No algorithm decides, given a finite signature of recursive type-constructor definitions and two closed named types $\tau$ and $\sigma$ over that signature, whether $\tau\leq\sigma$ in the coinductive structural subtyping relation. Here decidability is in the sense of multi-stack machines, and a closed named type has no free type parameters or type variables.

The result holds even when every defining body is a nonempty record and every constructor has at most one type parameter. In particular, the reduction does not require function types or quantifiers.

## Depends on

- [Coinductive structural subtyping for type constructors](coinductive-structural-subtyping-for-type-constructors.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of guarded BPA simulation](undecidability-of-guarded-bpa-simulation.md)
- [BPA simulation as structural subtyping](bpa-simulation-as-structural-subtyping.md)

## Proof sketch

From a finite guarded BPA specification, compute the signature of the end-marker record encoding. It contains one unary constructor per process variable and two nullary constructors, for the empty-process continuation and the type carried by the end marker. All bodies are nonempty records. For input processes $p$ and $q$, compute their closed encodings $E(p)$ and $E(q)$. The encoding theorem says that $p$ is simulated by $q$ exactly when $E(q)\leq E(p)$. A structural subtyping decider would therefore decide guarded BPA simulation.

## Remarks

The same undecidability holds with nonempty variant records and no ordinary records. The variant encoding reverses the comparison: $p$ is simulated by $q$ exactly when $E(p)\leq E(q)$ for the variant encodings. Both fragments use the coinductive interpretation of structural subtyping.

## Sources

- Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>; [arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.2, p. 10, Theorem 2.3, Corollary 2.4, and the variant-record remark following Corollary 2.4.
