# MLSR satisfaction and satisfiability

The data of the semantics of the modal logic of
stepwise removal (van Benthem, Mierzewski and Zaffora Blando, "The modal logic of stepwise
removal") over relational models with indexed accessibility relations: a satisfaction relation
and a satisfiability predicate on the indexed formulas (the indexed version of the paper's
Definition 2.1), uniform in the index type, together with the clauses they satisfy: the usual
clauses for atoms, falsity, Booleans and possibility, the removal clause of the paper's
Definition 1.1 evaluating the postcondition in the deletion submodel, the satisfiability
description, and agreement with Kripke satisfaction on the embedded basic-modal fragment. The
paper's own language (Definition 2.1) has a single diamond and no primitive falsity,
`φ ::= p | ¬φ | (φ ∨ φ) | ◇φ | ⟨-φ⟩φ`, and its removal clause (Definition 1.1) is stated for a
model `(W, R, V)` with a single relation `R`.

## Remarks

The source's syntax (van Benthem, Mierzewski and Zaffora Blando, *The modal logic of stepwise removal*, arXiv:2103.05117v1, Definition 2.1) is

$$
\varphi:= p\,|\,\neg\varphi\,|\,(\varphi\vee\varphi)\,|\,\Diamond\varphi\,|\,\langle-\varphi\rangle\varphi,
$$

"with $p\in\mathsf{PROP}$. Dual modal operators $\Box, [-\varphi]$ are defined as usual." Its removal clause (Definition 1.1) reads, for a relational model $\mathcal{M}=(W, R, V)$ with $R\subseteq W\times W$,

$$
\mathcal{M}, s\models \langle-\varphi\rangle\psi \text{ iff there is a point } t \neq s \text{ in } \mathcal{M} \text{ with } \mathcal{M}, t \models \varphi \text{ and } \mathcal{M}-\{t\}, s\models\psi,
$$

"where $\mathcal{M}-\{t\}$ is the submodel of $\mathcal{M}$ having just the point $t$ removed from its domain". The semantics here has one diamond $\Diamond_i$ for each relation $R_i$ and primitive falsity $\bot$.
