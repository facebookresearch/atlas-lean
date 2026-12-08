# Substitute

Fix a type $I$ of unary modalities, an atom type $A$, and a map $\sigma$ assigning an indexed modal formula to every atom of $A$. The simultaneous substitution $\widehat\sigma$ sends an atom $a$ to the formula $\sigma(a)$ and preserves falsity. It commutes with negation, disjunction and every modality: in particular, $\widehat\sigma(\langle i\rangle\varphi)=\langle i\rangle\widehat\sigma(\varphi)$. Inserted formulas are not substituted into again. For example, if $\sigma(p)=q$ and $\sigma(q)=\bot$, then $\widehat\sigma(p)=q$, not $\bot$.

## Sources

- [Recursive definition](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/ModalProducts.lean#L113-L120). Closure of a normal logic under this operation is a separate predicate, not part of the substitution function.
