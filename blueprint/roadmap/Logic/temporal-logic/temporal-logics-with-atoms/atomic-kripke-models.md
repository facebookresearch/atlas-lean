# Atomic Kripke models

**Definition.** Let a group $G$ act on a type $A$ of atoms, on a type $X$ and on a type $P$ of basic propositions. An *atomic Kripke model* over $A$ and $G$ is a [Kripke model](../../modal-logic/kripke-semantics/kripke-model.md) on the nonempty carrier $X$ with propositions $P$, transition relation $\to$ and valuation $\models$, together with a set $K \subseteq X$ of actual states, possibly empty and not necessarily invariant under $G$, such that
- every transition stays in $K$: if $x \to y$ then $x, y \in K$;
- propositions are true only at states: if $x \models p$ then $x \in K$;
- each state in $K$ and each proposition in $P$ has a finite support;
- one finite set of atoms supports $K$, $\to$ and $\models$ together.

Here a finite set $S$ of atoms *supports* an element when every element of $G$ fixing $S$ pointwise fixes it. The model is *orbit-finite* if $K$ is orbit-finite, and *deterministic* if each state in $K$ has exactly one successor in $K$. Equality atoms use the permutations of a countably infinite set, and ordered atoms use the order automorphisms of the rationals (Klin and Łełyk, Definition 4.4).

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; numbers from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 2 (deterministic Kripke models, in the paragraph on LTL after Definition 2.5), Section 3 (sets with atoms, equality and ordered atoms, Example 3.3) and Section 4 (Definition 4.4).
