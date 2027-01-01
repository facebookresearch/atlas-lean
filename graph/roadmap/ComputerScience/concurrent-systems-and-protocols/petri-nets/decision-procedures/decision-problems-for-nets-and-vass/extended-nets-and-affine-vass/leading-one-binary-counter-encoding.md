# Leading-one binary encoding distinguishes the words stored by two affine counters

Let $(u_1,v_1),\ldots,(u_m,v_m)$ be a finite list of pairs of binary words, with $m\ge 0$ and empty words allowed. For each $1\le j\le m$, let $\widetilde v_j$ be obtained from $v_j$ by replacing each bit $b$ by its marked copy $\widetilde b$. Starting at $(x,y)=(1,1)$, read $u_1\widetilde v_1\cdots u_m\widetilde v_m$ from left to right. An unmarked $b\in\{0,1\}$ updates the pair to $(2x+b,y)$, and a marked $\widetilde b$ updates it to $(x,2y+b)$. The resulting pair is

$$
\bigl(\operatorname{val}_2(1u_1\cdots u_m),\operatorname{val}_2(1v_1\cdots v_m)\bigr),
$$

where $\operatorname{val}_2(c_1\cdots c_k)=\sum_{i=1}^k c_i2^{k-i}$ for a binary word of length $k$, and juxtaposition denotes concatenation. In particular, the two final coordinates are equal exactly when $u_1\cdots u_m=v_1\cdots v_m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Christoph Haase and Simon Halfon, *Integer Vector Addition Systems with States*, Reachability Problems (RP 2014), LNCS 8762, 2014, doi:10.1007/978-3-319-11439-2_9, arXiv:1406.2590v2, Appendix A.2, proof of Lemma 15, pp. 14–15 (digit updates).
- Michael Blondin, Christoph Haase, Filip Mazowiecki and Mikhail Raskin, *Affine Extensions of Integer Vector Addition Systems with States*, Logical Methods in Computer Science 17(3), article 1, 2021, doi:10.46298/lmcs-17(3:1)2021, arXiv:1909.12386v3, Section 6, proof of Proposition 6.3, pp. 1:16–1:17 (leading one and the two doubling matrices).
