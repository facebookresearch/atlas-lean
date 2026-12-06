# Formula

Fix a type $I$ of modality indices and a type $A$ of atoms. An indexed unary modal formula is generated from atoms $a\in A$, falsity, negation, binary disjunction, and one unary possibility operator $\langle i\rangle$ for each $i\in I$. There are no binders. The underlying syntax represents the argument of each modality by a function from a one-element type to formulas, so it supplies exactly one subformula. Its primitive modality is possibility, not necessity; the dual box is obtained by negation. This definition is syntax: it does not choose component frames or a product model.

## Sources

- [The indexed unary formula type](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/ModalProducts.lean#L33-L38); pinned CSLib [linear signature](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Data/PFunctor/Basic.lean#L90-L92), [formula constructors](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L49-L60) and [possibility satisfaction clause](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L23-L30).
