# Idealized Algol and functor-category semantics

*Idealized Algol* combines a call-by-name higher-order functional core (PCF) with stack-allocated imperative local variables, and its standard denotational model lives in a *functor category* $\mathbf{Cpo}^{\mathcal{W}}$ indexed by a category $\mathcal{W}$ of store shapes to capture variable allocation and deallocation.

Types of Idealized Algol include expressions $\mathbf{exp}[\tau]$, commands $\mathbf{comm}$, storage variables $\mathbf{var}[\tau]$, and higher-order procedures $\theta_1 \to \theta_2$, with block allocation $\mathbf{new}\, x\, \mathbf{in}\, C$ introducing a fresh variable scoped to $C$. Let $\mathcal{W}$ be the category whose objects are store shapes $W$, sets of states that are finite products of the value sets of the storage cells (the sets themselves can be infinite), and whose morphisms $f : W \to W'$ model store expansion $W' \cong W \times V$ (with projection and update structure). In the functor category $\mathbf{Cpo}^{\mathcal{W}}$:

- each type $\theta$ denotes a covariant functor $\llbracket \theta \rrbracket : \mathcal{W} \to \mathbf{Cpo}$;
- commands denote state transformers $\llbracket \mathbf{comm} \rrbracket(W) = (W \to W_\bot)$;
- procedure types use the cartesian closed functor-category exponential $\llbracket \theta_1 \to \theta_2 \rrbracket(W) = \mathbf{Nat}(\mathcal{W}(W, -) \times \llbracket \theta_1 \rrbracket, \llbracket \theta_2 \rrbracket)$, ensuring procedures remain valid across arbitrary future local-variable allocations.

## Depends on

- [Adequacy](../../../programming-language-semantics/pcf-and-computational-adequacy/adequacy.md)

## Proof depends on

None.

## Sources

- J. C. Reynolds, "The Essence of Algol", in *Algorithmic Languages*, North-Holland, 1981, pp. 345–372, [CMU SCS Archive](https://www.cs.cmu.edu/~jcr/essence.pdf), Sections 1–4.
- F. J. Oles, *A Category-Theoretic Approach to the Semantics of Programming Languages*, PhD thesis, Syracuse University, 1982, [Surface Archive](https://surface.syr.edu/eecs_techreports/), Chapters 3–5.
