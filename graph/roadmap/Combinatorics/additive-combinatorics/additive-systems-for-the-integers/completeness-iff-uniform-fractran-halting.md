# Completeness is equivalent to uniform Fractran halting

For every nonempty finite Fractran program $F$ of positive fractions, its canonical collection $\mathcal A_F$ is an additive system for $\mathbb Z$ if and only if $F$ halts on every positive integer input. In the convention that also admits input $0$, it halts there immediately.

If $F$ halts on every positive input, start the canonical trajectory at an arbitrary integer. It enters the simulation range. From there it either is already zero or follows a positive Fractran input to a halt and hence to zero. The trajectory criterion gives completeness. Conversely, if $\mathcal A_F$ is complete, its sumset contains the integer encoding each positive Fractran input. The input encoding criterion then gives halting for each of those inputs.

## Depends on

- [The canonical collection of a Fractran program](fractran-type-canonical-collection.md)
- [Additive systems for a commutative monoid](additive-systems-for-a-commutative-monoid.md)
- [Fractran programs](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

- [Every integer trajectory enters the Fractran range](fractran-range-entry.md)
- [Forward simulation inside the Fractran range](fractran-forward-simulation.md)
- [Encoding a Fractran input as an integer trajectory](fractran-input-embedding.md)
- [Completeness of the indexed places is equivalent to every trajectory reaching zero](is-additive-system-iff.md)
- [Completeness of the unordered collection agrees with completeness of the indexed places](is-additive-system-collection-iff.md)

## Sources

- Andrei Zabolotskii, “Additive systems for $\mathbb Z$ are undecidable,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 241–253, [doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16). In [arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2), see §4, Corollary 1 and Theorem 2 with its proof (pp. 9–10).
