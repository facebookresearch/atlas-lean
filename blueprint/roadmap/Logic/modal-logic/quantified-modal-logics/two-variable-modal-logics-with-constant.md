# Two-variable modal and intermediate predicate logics with constant domains are undecidable

The two-variable fragment of first-order intuitionistic logic extended with the constant domain principle is undecidable, and so are the two-variable fragments of many quantified modal logics with constant domains.

**Theorem (Gabbay and Shehtman; Kontchakov, Kurucz and Zakharyaschev).**

1. (Gabbay and Shehtman.) The two-variable fragment of first-order intuitionistic logic [$\mathbf{QInt}$](../../first-order-logic/intuitionistic-first-order-logic/undecidable-fragments/quantified-intuitionistic-logic-qint.md) extended with the constant domain principle

$$
\forall x\,(P(x) \vee q) \to \forall x\, P(x) \vee q
$$

is undecidable.
2. For a propositional modal logic $L$ having a Kripke frame that contains a point with infinitely many successors, the two-variable fragment of the [quantified modal logic](quantified-modal-logic-ql.md) of $L$ with constant domains is undecidable.

Here two-variable fragments consist of the formulas without constants, function symbols or equality in which only two individual variables occur. For clause 2, Kontchakov, Kurucz and Zakharyaschev note that their tiling proof for expanding domains also goes through with constant domains, which Gabbay and Shehtman had shown undecidable with a more involved reduction; the copies read state Gabbay and Shehtman's result only as undecidability of the two-variable fragment of first-order modal logics with constant domains ("most" such logics in the third source), without naming its hypothesis on $L$. Kontchakov, Kurucz and Zakharyaschev also proved the corresponding results for expanding domains and for intuitionistic logic without the constant domain principle.

## Depends on

- [Quantified intuitionistic logic QInt](../../first-order-logic/intuitionistic-first-order-logic/undecidable-fragments/quantified-intuitionistic-logic-qint.md)
- [Quantified modal logic QL](quantified-modal-logic-ql.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/wang-tiles/part-02/the-tiling-problem-is-undecidable.md)

## Expansion

The copies read give no proof of clause 1. Clause 2 follows the proof of Theorem 2 of Kontchakov, Kurucz and Zakharyaschev, which reduces the $\mathbb{N} \times \mathbb{N}$ tiling problem (equivalent by compactness to the tiling problem for the plane) and, as they note, goes through with constant domains. A good expansion links Gabbay and Shehtman's reduction for clause 1, with the undecidable problem it starts from.

## Sources

- D. M. Gabbay and V. B. Shehtman, "Undecidability of modal and intermediate first-order logics with two individual variables", *Journal of Symbolic Logic* 58(3):800–823, 1993, doi:10.2307/2275098 (original source, cited beside the copies read).
- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:10.2178/bsl/1122038996; read in the authors' open-access copy at <https://kuag19.github.io/homepage/expfo.pdf>: Section 1 (clause 1, and clause 2 as "the same result for first-order modal logics with constant domains" obtained by Gabbay and Shehtman) and Section 3 (Theorem 2 and the remarks before it and after its proof, including that the proof also goes through for modal logics with constant domains).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, doi:10.1016/j.apal.2006.01.001; read in the authors' open-access copy at <http://titan.dcs.bbk.ac.uk/~michael/expand.pdf>: Section 1, which states that the two-variable fragment of most first-order modal logics with constant domains is undecidable.
