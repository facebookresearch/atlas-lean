# Dehn's algorithm solves the word problem of a Dehn presentation

Let $(u_j,v_j)_{j=1}^n$ be a Dehn presentation on a finite set $S$. Then the word problem for the presented group $\langle S\mid u_jv_j^{-1}\ (j=1,\dots,n)\rangle$, with respect to the generators $S$, is solvable: given a word $w$ over $S\cup S^{-1}$, repeatedly replace a subword $u_j$ by the shorter word $v_j$; $w$ represents the identity if and only if this process reaches the empty word, and it stops after at most $|w|$ replacements.

## Expansion

Statement prerequisites:

- [Dehn presentation](dehn-presentation.md)
- [Solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)

Proof prerequisites:

- [Dehn presentation](dehn-presentation.md)

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 6.4.1 and Proposition 6.4.6.
