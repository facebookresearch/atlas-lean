# The theory of graphs is hereditarily undecidable

The first-order theory of the class of all graphs is undecidable and, being finitely axiomatizable, hereditarily undecidable; it also represents the maximum of the interpretability ordering.

**Theorem (Rogers).** A *graph* is a set with a symmetric irreflexive binary relation (the usual convention; the source does not restate it). Let $\mathcal{G}$ be the class of all graphs. Then $\mathrm{Th}(\mathcal{G})$ is undecidable.

Since $\mathrm{Th}(\mathcal{G})$ is undecidable and finitely axiomatizable, it is hereditarily undecidable in the sense of [hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md): $\mathrm{Th}(\mathcal{G}) \leq T$ implies that $T$ is undecidable. It also represents the maximum element of $\leq$.

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The copy read cites Rogers for the undecidability without proof and derives hereditary undecidability from finite axiomatizability: if $\mathrm{Th}(\mathcal{G}) \leq T_2$ with $T_2$ decidable, then a decision procedure for $\mathrm{Th}(\mathcal{G})$ would follow. A good expansion gives Rogers's reduction, which interprets an undecidable theory in graphs, and links the undecidable theory it starts from.

## Sources

- H. Rogers, "Certain logical reduction and decision problems", *Annals of Mathematics* 64(2):264–284, 1956, doi:10.2307/1969974 (original source, cited beside the copy read).
- R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of Symbolic Logic* 59(4):1254–1262, 1994, doi:10.2307/2275703; read in the author's open-access copy at <https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf>: Section 1 (the maximum element $\mathrm{Th}(\mathcal{G})$, its undecidability citing Rogers, and implication (1)).
