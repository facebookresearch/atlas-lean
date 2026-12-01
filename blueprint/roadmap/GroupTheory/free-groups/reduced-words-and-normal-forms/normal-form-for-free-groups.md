# Reduced-word normal form of an element of a free group

Let $S$ be a set. A word over $S$, a finite list of letters $s^{+1}$ and $s^{-1}$ with $s\in S$, is **reduced** if no two adjacent letters are $s^{\varepsilon}$ and $s^{-\varepsilon}$. Every word reduces, by deleting adjacent inverse pairs, to exactly one reduced word, its reduced form. Every element $x$ of the free group $F(S)$ has a **normal form** $\operatorname{toWord}(x)$: the reduced form of any word that represents $x$, which does not depend on the chosen representative.

The normal form is a reduced word, it represents $x$, and distinct elements have distinct normal forms; so every element of $F(S)$ is represented by exactly one reduced word. The normal form of a product $xy$ is the reduced form of the concatenation of the normal forms of $x$ and $y$.

## Sources

- Mathlib, [`FreeGroup.toWord`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L192 "FreeGroup.toWord").
- Mathlib also proves the properties in the second paragraph: `FreeGroup.isReduced_toWord`, `FreeGroup.mk_toWord`, `FreeGroup.toWord_injective` and `FreeGroup.toWord_mul`, in the same module.
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, "Free groups", the summary after Proposition 2.2.
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 2.3.5 and Corollary 2.3.6.
