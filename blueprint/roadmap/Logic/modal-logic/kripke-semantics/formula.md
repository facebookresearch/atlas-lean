# Modal formulas

For a type $\alpha$ of atoms, the formulas of basic modal logic over
$\alpha$ are generated as follows: every atom $p \in \alpha$ is a formula; falsity $\bot$ is a
formula; if $\varphi$ and $\psi$ are formulas then so is the implication $\varphi \to \psi$; and
if $\varphi$ is a formula then so is the necessity formula $\Box\varphi$.

## Remarks

There are no binders in this grammar. The arrow is part of the object language: forming $\varphi\to\psi$ does not assert derivability or semantic consequence. Negation and possibility are abbreviations, $\neg\varphi=(\varphi\to\bot)$ and $\Diamond\varphi=\neg\Box\neg\varphi$.

## Sources

- [Definition of the formula type and its derived connectives](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Kripke.lean#L33-L71).
