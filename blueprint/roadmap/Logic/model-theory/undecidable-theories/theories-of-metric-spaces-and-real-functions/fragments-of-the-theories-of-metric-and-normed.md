# Validity of ∃∀ sentences over classes of metric spaces is undecidable

Validity over any class of metric spaces containing the integer line is undecidable already for prenex sentences with an existential block followed by a universal block, although validity of universal-existential sentences in all metric spaces is decidable.

**Setting.** The structures are two-sorted, with a sort of scalars, interpreted as the ordered field of real numbers with $+$, $\cdot$, $<$, $0$, $1$ (the source's language also has a constant for every rational number and scalar negation, which does not change the quantifier prefixes), and a sort of points. The language of metric spaces adds a distance function $d$ from pairs of points to scalars. A sentence is $\forall\exists$ if it is in prenex form $\forall x_1\cdots\forall x_n\,\exists y_1\cdots\exists y_m\,\phi$ with $\phi$ quantifier-free and variables of either sort, and $\exists\forall$ if the blocks are exchanged. A sentence is *valid* in a class of structures if it holds in every member.

**Theorem (Solovay, Arthan and Harrison).** If $\mathcal C$ is any class of metric spaces that includes the metric space $\mathbb Z$ with $d(x,y)=|x-y|$, then the set of $\exists\forall$ sentences valid in $\mathcal C$ is undecidable (Theorem 9 of the source).


## Depends on

- [Metric on a set, as a function](../../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/is-metric-fn.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12), pp. 1765–1802, 2012, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); read in arXiv:0904.3482v3 ([arXiv](https://arxiv.org/abs/0904.3482v3)), whose numbering is used: the subsections on the decidability of the $\forall\exists$ fragment and the undecidability of the $\exists\forall$ fragment for metric spaces (Theorems 8 and 9, Section 4) and the languages of Section 2.
