# Free groups of finite rank have solvable word problem

Let $n$ be a natural number and let $F_n$ be the free group on $n$ generators $x_1,\dots,x_n$. The word problem is solvable for the identity homomorphism of $F_n$, in the sense of [Solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md): there is an algorithm that decides, for each word $w$ in the letters $x_i^{\pm1}$, whether $w$ represents the identity of $F_n$.

**Proof sketch.** The algorithm cancels adjacent inverse pairs until none is left and answers yes exactly when the resulting reduced word is empty.

**Remark (not part of the statement).** More generally, the word problem of a free group with respect to a finite free generating set is solvable.

## Expansion

Statement prerequisites:

- [Solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Free group](../free-group.md)

Proof prerequisites:

- [Reduced-word normal form of an element of a free group](normal-form-for-free-groups.md)

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Corollary 2.3.7.
