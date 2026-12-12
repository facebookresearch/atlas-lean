# The witness class has finite VC dimension exactly at FIN

Let $W_j$ be the $j$th computably enumerable set in the standard numbering, and let $\mathcal H_j$ be the corresponding class in the cardinality-cutoff family of eventually constant binary hypotheses. For every $j\in\mathbb N$,

$$
\operatorname{VCdim}(\mathcal H_j)<\infty\quad\Longleftrightarrow\quad W_j\text{ is finite}.
$$

Here VC dimension is the supremum of the sizes of finite sets on which the class realizes every binary labeling; unbounded sizes give infinite VC dimension.

## Depends on

- [The hypothesis family indexed by c.e. set sizes](finiteness-witness-family.md)
- [The finiteness index set FIN](../../../../../../TheoryOfComputation/computability/finiteness-problem-for-programs/finite-code.md)
- [Shattering a finite set by realizing all its traces](../../../sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/trace-family-eq-univ-iff.md)

## Proof depends on

- [Shattering is realizing all traces on a finite set](../../../sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/set-shatters-iff-card-trace-family.md)
- [Finite traces of a list equal its trace family](../../../sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/finite-traces-eq-trace-family.md)

## Sources

- Tom F. Sterkenburg, [“On characterizations of learnability with computable learners”](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §4.2, proof of Proposition 13, finite and infinite cases for $W_j$.
