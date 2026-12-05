# Dehn presentation

Let $S$ be a finite set and let $S^{-1}$ be a set of formal inverses of its elements. A **Dehn presentation** on $S$ is a finite non-empty family $(u_j,v_j)_{j=1}^{n}$ of pairs of words over $S\cup S^{-1}$ such that

1. $v_j$ is shorter than $u_j$ for every $j$;
2. every non-empty word over $S\cup S^{-1}$ that represents the identity of the presented group $\langle S\mid u_jv_j^{-1}\ (j=1,\dots,n)\rangle$, its relators read as elements of the free group $F(S)$, contains some $u_j$ as a subword (a contiguous block of letters).

It presents the group $\langle S\mid u_jv_j^{-1}\ (j=1,\dots,n)\rangle$. For example, with $\varepsilon$ the empty word, the pairs $(xx^{-1},\varepsilon)$, $(x^{-1}x,\varepsilon)$, $(yy^{-1},\varepsilon)$, $(y^{-1}y,\varepsilon)$ form a Dehn presentation on $\{x,y\}$ of the free group of rank $2$, while the single pair $(xyx^{-1}y^{-1},\varepsilon)$ is not a Dehn presentation of $\mathbb{Z}^2$: the word $yxy^{-1}x^{-1}$ represents the identity and does not contain $xyx^{-1}y^{-1}$.

## Depends on

- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

None.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 6.4.4 and Example 6.4.5.
