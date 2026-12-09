# Logics between QK ⊕ bf and QGL ⊕ bf or QGrz ⊕ bf are undecidable with two variables and one monadic letter

Let $\mathit{bf}$ be the Barcan formula $\forall x\, \Box P(x) \to \Box\, \forall x\, P(x)$, for a monadic predicate letter $P$ of the [quantified modal language](../quantified-modal-logic-ql.md), and for a set $L$ of formulas let $L \oplus \mathit{bf}$ be the least set of formulas that contains $L$ and $\mathit{bf}$ and is closed under predicate substitution, modus ponens, generalization and necessitation. Let $\mathbf{QK}$, $\mathbf{QT}$, $\mathbf{QD}$, $\mathbf{QK4}$, $\mathbf{QS4}$, $\mathbf{QGL}$ and $\mathbf{QGrz}$ be the [quantified modal logics](../quantified-modal-logic-ql.md) of the propositional normal modal logics [K](../../normal-modal-logics/k.md), [T](../../normal-modal-logics/t.md), D (the extension of K by the instances of [axiom D](../../kripke-semantics/axiom-d.md)), [K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md), [S4](../../normal-modal-logics/s4.md), [GL](../../provability-logic-gl/gl.md) and Grz (the extension of S4 by the instances of [Grzegorczyk's axiom](../../normal-modal-logics/grz.md)).

1. Let $L$ be a set of formulas closed under these rules such that $\mathbf{QK} \oplus \mathit{bf} \subseteq L \subseteq \mathbf{QGL} \oplus \mathit{bf}$ or $\mathbf{QK} \oplus \mathit{bf} \subseteq L \subseteq \mathbf{QGrz} \oplus \mathit{bf}$. Then $L$ is undecidable in the [two-variable language with a single monadic predicate letter](two-variable-language-with-one-monadic-letter.md).
2. $\mathbf{QK} \oplus \mathit{bf}$, $\mathbf{QT} \oplus \mathit{bf}$, $\mathbf{QD} \oplus \mathit{bf}$, $\mathbf{QK4} \oplus \mathit{bf}$, $\mathbf{QS4} \oplus \mathit{bf}$, $\mathbf{QGL} \oplus \mathit{bf}$ and $\mathbf{QGrz} \oplus \mathit{bf}$ are undecidable in this language.

## Remarks

The source states: "Remark 2.8. Theorem 2.6 and Corollary 2.7 hold true if we replace every logic $L$ mentioned in their statements with $L \oplus \mathit{bf}$, where $\mathit{bf} = \forall x\, \Box P(x) \to \Box\, \forall x\, P(x)$; adding $\mathit{bf}$ to $L$ forces us to consider only predicate frames for $L$ with constant domains." (p. 9). Item 1 is Theorem 2.6 with its bounds $\mathbf{QK}$, $\mathbf{QGL}$ and $\mathbf{QGrz}$ so replaced, and item 2 is Corollary 2.7 so replaced. The page reads the source's $\oplus$ as the closure under the rules of its definition of $\mathbf{Q}L$: "Given a propositional normal modal logic $L$, let $\mathbf{Q}L$ be $\mathbf{QCl} \oplus L$ where $\oplus$ is the operation of closure under (predicate) substitution, modus ponens, generalization, and necessitation." (p. 4).

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)
- [Extra axioms of the modal logic K](../../normal-modal-logics/k.md)
- [Extra axioms of T](../../normal-modal-logics/t.md)
- [Axiom D](../../kripke-semantics/axiom-d.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Extra axioms of S4](../../normal-modal-logics/s4.md)
- [Extra axioms of the provability logic GL](../../provability-logic-gl/gl.md)
- [Grz](../../normal-modal-logics/grz.md)
- [The two-variable language with a single monadic predicate letter](two-variable-language-with-one-monadic-letter.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Two-variable quantified modal logics with expanding domains are undecidable](../two-variable-quantified-modal-logics-with.md)
- [GL proves axiom 4](../../provability-logic-gl/axiom-four-gl.md)

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:[10.1007/s11225-018-9815-7](https://doi.org/10.1007/s11225-018-9815-7); read as [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), a corrected version of the published paper, whose page numbers are used: Section 2.1, p. 4 ($\mathbf{Q}L$ and $\oplus$), and Section 2.2, Remark 2.8, p. 9. Correction: *Studia Logica* 110(2):597–598, 2022, doi:[10.1007/s11225-021-09977-8](https://doi.org/10.1007/s11225-021-09977-8), which corrects the proof of Theorem 2.6 and the formulas of Section 2.3 and points to the arXiv text for the corrected paper.
