# A countable subfamily covers a family of measurable sets up to null sets

Let $\mu$ be an s-finite measure on a set $\alpha$ with a σ-algebra (a countable sum of finite measures; every σ-finite measure is s-finite), and let $C$ be a family of measurable subsets of $\alpha$, of any cardinality. Then there is a countable subfamily $D \subseteq C$ such that every $s \in C$ is contained in $\bigcup D$ up to a $\mu$-null set: $\mu\big(s \setminus \bigcup D\big) = 0$ for every $s \in C$. The null set may depend on $s$. For example, with Lebesgue measure on $\mathbb{R}$ and $C$ the family of all singletons, $D = \varnothing$ works, although $\bigcup C = \mathbb{R}$.

## Proof sketch

For a finite measure, let $m$ be the supremum of $\mu(\bigcup D)$ over countable $D \subseteq C$; a countable union of countable subfamilies whose measures approach $m$ is a countable subfamily $D$ with $\mu(\bigcup D) = m$. For $s \in C$, adding $s$ to $D$ cannot raise the measure above $m$, so $s \cup \bigcup D$ and $\bigcup D$ agree up to a null set. For an s-finite measure, apply this to each finite summand and take the union of the countably many countable subfamilies.

## Sources

- Mathlib, [MeasureTheory.Measure.exists_ae_subset_biUnion_countable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L353 "MeasureTheory.Measure.exists_ae_subset_biUnion_countable"), module `Mathlib.MeasureTheory.Measure.Typeclasses.SFinite`, at the pinned Mathlib commit.
