# The hom object as an endpoint fibre

Let $C$ be an $(n+1)$-fold Segal space, $n\ge 0$, in Kan complexes. Keep the order of its simplicial directions. Write $A=C_{1,\bullet}$ and $B=C_{0,\bullet}$, where the bullet denotes all $n$ remaining directions. Source and target are $d_1,d_0:A\to B$ in the first direction. Objects are vertices of $O=C_{0,\ldots,0}$.

For objects $x,y$, define the $n$-fold diagram of morphisms from $x$ to $y$ by

$$
H_C(x,y)=\lbrace x\rbrace\times^h_B A\times^h_B\lbrace y\rbrace.
$$

This is the homotopy fibre of $(d_1,d_0)$ at $(x,y)$. The points are constant diagrams, mapped into $B$ by the degeneracies from $O$. Essential constancy gives a levelwise equivalence from the constant diagram on $O$ to $B$, not a literal identification. Use a diagram-fibrant representative of the homotopy pullback, with the same choice of projective or injective presentation in the remaining directions.

For $n=0$ the result is a space. In the Reedy-fibrant one-fold model the map $C_1\to C_0\times C_0$ is a fibration, and the ordinary fibre represents $H_C(x,y)$. The identity at $x$ is $s_0x$.

## Depends on

- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)
- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=28), *Algebraic & Geometric Topology* 19 (2019), Definitions 2.3–2.4 and Remark 2.5 (pp. 552–553), Definition 2.17 (p. 560).
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3#page=11), *Advances in Mathematics* 307 (2017), arXiv:1502.06526v3, Definitions 2.6–2.7 (p. 11), Lemma A.8, Proposition A.9 and Example A.10 (pp. 54–56) for the diagram presentations.
- Charles Rezk, [*A model for the homotopy theory of homotopy theory*](https://arxiv.org/pdf/math/9811037v3#page=11), *Transactions of the American Mathematical Society* 353 (2001), arXiv:math/9811037v3, §5.1 (p. 11) for the Reedy-fibrant case.
