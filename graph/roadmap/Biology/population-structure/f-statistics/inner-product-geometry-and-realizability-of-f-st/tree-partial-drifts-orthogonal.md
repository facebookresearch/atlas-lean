# Partial drifts on distinct tree edges are orthogonal

Let a finite rooted tree have its edges directed away from the root. On one probability space, assign to each vertex $u$ a random allele frequency $P_u$ taking values in $[0,1]$. The depth of a vertex is the number of edges on its path from the root. Assume that $\mathbb E[P_v\mid P_u]=P_u$ almost surely for each edge $u\to v$. For every pair of distinct edges $u\to v$ and $a\to b$, assume that $P_v$ and $P_b$ are conditionally independent given $(P_u,P_a)$, and that if the depth of $a$ is at most the depth of $u$, then $P_v$ and $P_a$ are conditionally independent given $P_u$. The two parent vertices may coincide. For each edge $e=u\to v$ write $D_e=P_v-P_u$. Then $\mathbb E[D_eD_f]=0$ for every pair of distinct edges $e,f$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Soraggi and C. Wiuf, "General theory for stochastic admixture graphs and F-statistics", Theoretical Population Biology (2019), doi:10.1016/j.tpb.2018.12.002, arXiv:1807.07593v1, §3, Definition 5(iii) and Lemma 1; Appendix A, equations (11)–(13); Appendix B, proof of Lemma 1, pp. 21–22.
