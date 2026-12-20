# Submodules of module presheaves and sheaves

Let $R$ be a presheaf of rings and $M$ a presheaf of $R$-modules. A presheaf submodule chooses an $R(U)$-submodule $N(U)$ of each $M(U)$, with restriction carrying $N(U)$ into $N(V)$ along every arrow $V\to U$. For a module sheaf over a sheaf of rings on a site, a sheaf submodule must also have local membership: if a section of $M(U)$ restricts into $N$ on a covering sieve of $U$, then it belongs to $N(U)$.

## Idea

Restriction stability tests a section already known to lie in the submodule. Local membership tests the converse direction: membership of the restrictions on a cover must suffice to recognise the original section.

## Statements

- [Submodules of sheaves of modules — definition](statement.md) (`SheafOfModules.Submodule`)

## In Mathlib

- [For a subpresheaf of modules, only the restriction stability is needed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Presheaf/Submodule.lean#L42 "PresheafOfModules.Submodule")
