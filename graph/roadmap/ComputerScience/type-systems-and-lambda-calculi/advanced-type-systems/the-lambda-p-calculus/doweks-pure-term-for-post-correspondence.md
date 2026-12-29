# Dowek's pure term for Post correspondence

Let $D=\{(u_1,v_1),\ldots,(u_n,v_n)\}$ be a Post correspondence instance over $\{A,B\}$. Use the variables of the [encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) $\Gamma_0$ and write $\widetilde w$ for the pure term encoding a word $w$.

With fresh $f,g,h,y$, put $I=\lambda y.\,y$ and $K_d=\lambda y.\,d$. Write $G(q_1,\ldots,q_n)$ for $g\,q_1\cdots q_n$ and $G[q]$ for the same application with all $n$ arguments equal to $q$. For $n=0$ both notations give $g$. Define

$$
\begin{aligned}
N_D=\lambda f.\,\lambda g.\,\lambda h.\,f\ & (G[a])\\
 & (h\,(G(\widetilde{u_1},\ldots,\widetilde{u_n})))\\
 & (h\,(G(\widetilde{v_1},\ldots,\widetilde{v_n})))\\
 & (F\,c\,(G[I]))\\
 & (F\,d\,(G[K_d])).
\end{aligned}
$$

The five parenthesized terms are successive arguments of $f$.

## Depends on

- [Untyped locally closed term model](../../system-f/the-existing-untyped-beta-conversion-term-model/model.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)

## Proof depends on

None.

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §3, Definition 4, and §4, Definition 5 on p. 4 and the first display in the proof of Theorem 2 on p. 5.
