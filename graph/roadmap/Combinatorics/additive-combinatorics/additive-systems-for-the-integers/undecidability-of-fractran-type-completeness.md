# Undecidability of completeness for Fractran-type collections

There is no algorithm that takes a nonempty finite list $F$ of positive rational numbers, always terminates, and answers correctly whether the Fractran-type canonical collection $\mathcal A_F$ is complete. Completeness means that every integer has a unique finitely supported representation using one term from each place. The input to this decision problem is the finite program $F$, not an oracle for an infinite sequence of digit sets.

Such an algorithm would decide uniform Fractran halting on positive inputs. On the empty list one could answer yes immediately: no fraction applies. On every nonempty list one would run the putative completeness algorithm; by the halting equivalence its answer would be yes precisely when the program halts on every positive input. Uniform Fractran halting is undecidable.

## Depends on

- [The canonical collection of a Fractran program](fractran-type-canonical-collection.md)
- [Additive systems for a commutative monoid](additive-systems-for-a-commutative-monoid.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Completeness is equivalent to uniform Fractran halting](completeness-iff-uniform-fractran-halting.md)
- [Uniform halting of Fractran programs is Π⁰₂-complete](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/generalized-collatz-problem/uniform-halting-of-fractran-programs-is-pi02.md)

## Sources

- Andrei Zabolotskii, “Additive systems for $\mathbb Z$ are undecidable,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 241–253, [doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16). In [arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2), see §4, Theorem 2 and Corollary 2 (pp. 9–10).
