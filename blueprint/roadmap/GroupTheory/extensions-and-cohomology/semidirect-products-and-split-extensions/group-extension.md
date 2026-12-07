# Group extension

Let $N$, $E$ and $G$ be groups. A *group extension* of $G$ by $N$ with middle group $E$ is a pair of homomorphisms $\iota\colon N \to E$ and $\pi\colon E \to G$ forming a short exact sequence

$$
1 \to N \xrightarrow{\ \iota\ } E \xrightarrow{\ \pi\ } G \to 1,
$$

that is, $\iota$ is injective, $\pi$ is surjective, and the image of $\iota$ is the kernel of $\pi$. Terminology varies: some authors call this an extension of $N$ by $G$.

Not part of the definition: the image $\iota(N)$ is a normal subgroup of $E$, and $\pi$ induces an isomorphism $E / \iota(N) \cong G$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 3, "Extensions of groups", p. 50, including footnote 1 on terminology.
- C. Löh, *Geometric Group Theory*, lecture notes, version of July 29, 2022, <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>, Definition 1.3.2, p. 31.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`GroupExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupExtension/Defs.lean#L73 "GroupExtension").
