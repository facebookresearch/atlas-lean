# Homomorphisms out of a presented group (von Dyck's theorem)

Let $S$ be a set, let $R\subseteq F(S)$, let $G$ be a group, and let $f:S\to G$ be a map such that the homomorphism $\bar f:F(S)\to G$ extending $f$ sends every $r\in R$ to $e$. Then $f$ induces a group homomorphism $\langle S\mid R\rangle\to G$ that sends the class of each generator $s\in S$ to $f(s)$, and it is the only homomorphism with this property.

So to define a homomorphism out of a presented group it suffices to choose images of the generators that satisfy the relations.

## Sources

- Mathlib, [`PresentedGroup.toGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PresentedGroup.lean#L163 "PresentedGroup.toGroup").
- Mathlib proves the value on generators and the uniqueness as `PresentedGroup.toGroup.of` and `PresentedGroup.toGroup.unique`, in the same module.
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, Proposition 2.8.
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 1.2.18.
