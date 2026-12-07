# Ping-pong lemma for free groups

Let $I$ be a set with at least two elements, let $G$ be a group acting on a set $X$, and let $(a_i)_{i\in I}$ be elements of $G$. Suppose there are subsets $X_i,Y_i\subseteq X$ for $i\in I$ such that every $X_i$ is non-empty, the sets $X_i$ are pairwise disjoint, the sets $Y_i$ are pairwise disjoint, $X_i\cap Y_j=\emptyset$ for all $i,j\in I$, and

$$
a_i\cdot(X\setminus Y_i)\subseteq X_i,\qquad a_i^{-1}\cdot(X\setminus X_i)\subseteq Y_i\qquad(i\in I).
$$

Then the homomorphism $F(I)\to G$ from the free group on $I$ sending the $i$-th generator to $a_i$ is injective, so the $a_i$ freely generate a free subgroup of $G$. The elements $a_i$ need not generate $G$.

## Sources

- Mathlib, [`FreeGroup.injective_lift_of_ping_pong`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L971 "FreeGroup.injective_lift_of_ping_pong").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 3.3.1 (the two-generator version: if $a^n\cdot B\subseteq A$ and $b^n\cdot A\subseteq B$ for all $n\ne0$, with $A,B$ non-empty and $B\not\subseteq A$, then $\{a,b\}$ freely generates $\langle a,b\rangle$).
