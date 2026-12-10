# Stable model existence for DatalogMTL with negation over the rationals is undecidable

There is a finite list $P$ of [ground propositional DatalogMTL rules](../rule-2.md) with default negation, each of them [forward-propagating](../forward.md), such that [stable model existence on encoded bounded datasets](../has-stable-model-on.md) for $P$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Only the dataset is input, as a list of [fact codes](../fact-code.md). Each record contains a proposition number and two endpoint codes, each with an integer numerator, a nonnegative denominator and a closed-end flag. A record is valid only if both denominators are positive and the endpoints and flags specify a nonempty [bounded interval](../bounded-interval.md) of rationals. A list is a yes-instance exactly when it [decodes](../decode-data.md) to a bounded dataset $D$ such that $P$ and $D$ have a [stable model](../stable.md) over the rational timeline; a list with a malformed record is a no-instance.

## Remarks

The source's claims beyond the statement above. Wałęga, Tena Cucala, Cuenca Grau and Kostylev, arXiv:2306.07625v1:

- Theorem 3.4, on the set of admissible here interpretations for a fixed diagonal HT-model: “contains a unique least interpretation”.
- Theorem 3.7: “Let $\Pi$ be a positive program and let $\mathcal{D}$ be a dataset. An interpretation $\mathfrak{I}$ is a stable model of $\Pi$ and $\mathcal{D}$ if and only if $\mathfrak{I}$ is their least model.”
- Section 4, opening paragraph, on standard reasoning problems over the rationals for positive programs or programs with stratified negation: “$\mathrm{PSPACE}$-complete in data complexity”.
- Theorem 5.14, on stable model existence over the integers: “in EXPSPACE with respect to data complexity”.
- Theorem 5.18, on stable model existence over the integers for forward-propagating programs and bounded datasets: “PSPACE-complete with respect to data complexity”.

## Sources

- Przemysław A. Wałęga, David J. Tena Cucala, Bernardo Cuenca Grau and Egor V. Kostylev, "The Stable Model Semantics of Datalog with Metric Temporal Operators", Theory and Practice of Logic Programming 24(1), pp. 22–56, 2024, <https://doi.org/10.1017/S1471068423000315>; read in arXiv:2306.07625v1, <https://arxiv.org/abs/2306.07625v1>: Section 2 (timelines, intervals, metric atoms and their semantics), Definitions 3.1, 3.2 and 3.5 (rules and forward-propagating programs, HT-models, stable models), Theorem 3.4 (least interpretation), Theorem 3.7 (stable models of positive programs are the least models), Theorem 4.1 (main statement) and Theorems 5.14 and 5.18 (integer timeline), numbered as in arXiv:2306.07625v1.
