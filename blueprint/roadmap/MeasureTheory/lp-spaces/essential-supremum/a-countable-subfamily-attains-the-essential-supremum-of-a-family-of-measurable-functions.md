# A countable subfamily attains the essential supremum of a family of measurable functions

Let $\mu$ be a σ-finite measure on a set $X$ with a σ-algebra, let $I$ be an index set of any cardinality, and let $f_i \colon X \to [-\infty, \infty]$ be a measurable function for each $i \in I$. Then:

1. there is a countable $J \subseteq I$ such that the measurable function $h = \sup_{j \in J} f_j$ satisfies $f_i \le h$ $\mu$-almost everywhere for every $i \in I$;
2. there is a countable $J' \subseteq I$ such that the measurable function $g = \inf_{j \in J'} f_j$ satisfies $g \le f_i$ $\mu$-almost everywhere for every $i \in I$.

The exceptional null set may depend on $i$. The supremum and infimum of the empty family are $-\infty$ and $+\infty$; when $I$ is nonempty, $J$ and $J'$ can be taken nonempty by adding one index.

## Proof sketch

For each rational $q$, apply the countable-subfamily lemma for sets to the measurable sets $\{f_i > q\}$, $i \in I$: there is a countable $J_q \subseteq I$ with $\{f_i > q\} \subseteq \bigcup_{j \in J_q} \{f_j > q\}$ up to a null set, for every $i$. Let $J = \bigcup_q J_q$, which is countable, so $h$ is measurable. If $f_i(x) > h(x)$, choose a rational $q$ with $h(x) < q < f_i(x)$; then $x \in \{f_i > q\}$, while $f_j(x) \le h(x) < q$ for every $j \in J_q$. Hence $\{f_i > h\}$ lies in the countable union over $q$ of the null sets $\{f_i > q\} \setminus \bigcup_{j \in J_q} \{f_j > q\}$, which proves the first statement. The second follows by applying the first to the functions $-f_i$.

## Depends on

- [σ-finite measure](../../measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [A countable subfamily covers a family of measurable sets up to null sets](a-countable-subfamily-covers-a-family-of-measurable-sets-up-to-null-sets.md)
- [Suprema of sequences of measurable functions are measurable](../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)

## Sources

- Derived above from Mathlib, `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`, module `Mathlib.MeasureTheory.Measure.Typeclasses.SFinite`, at the pinned Mathlib commit. This is the form of the lemma that Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, use in the proof of Theorem 1 (Section 3.1).
