# Local semantic consequence over a class of Kripke models

Fix a set $A$ of atoms and a class $C$ of [Kripke models](../kripke-semantics/kripke-model.md) over $A$, with world types in the universe of $A$. For any set $\Gamma$ of [formulas](../kripke-semantics/formula.md), finite or infinite, and any formula $\varphi$, define $\Gamma\models_C\varphi$ by the following condition: at every world $w$ of every $M\in C$, if $M,w\models\gamma$ for **each** $\gamma\in\Gamma$, then $M,w\models\varphi$.

The same world $w$ is used throughout. The premises need not be true at other worlds. Taking $\Gamma=\varnothing$ says that $\varphi$ holds at all worlds of all models in $C$; it does not assert that a particular proof calculus derives $\varphi$.

## Sources

- [`Cslib.Modal.LocallyEntails`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Logics/Modal/Canonical.lean#L329-L332), definition of local semantic consequence.
