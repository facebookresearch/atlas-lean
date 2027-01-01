# Length gap in the minimum-weight triangulation reduction

For every positive planar 1-in-3-SAT instance $I$, including its rectilinear embedding, the construction in §8 of Mulzer and Rote produces a finite noncollinear point set $S_I\subseteq\mathbb{Q}^2$ in polynomial time. Let $w_I$ be the target weight in that construction: the total from the ideal gadget configurations and the optimal triangulations of the polygonal faces outside the wires, with shared boundaries counted only once. Let $m(S_I)$ be the minimum total Euclidean edge length of a triangulation with vertex set exactly $S_I$.

If $I$ has an exactly-one satisfying assignment, then $m(S_I)=w_I$. Otherwise,

$$
m(S_I)\geq w_I+\frac{7}{10000}.
$$

## Depends on

- [Positive planar 1-in-3-SAT is NP-complete](positive-planar-1-in-3-sat-is-np-complete.md), for the definition of the embedded input and the exactly-one condition.
- [Minimum-weight triangulation of a planar point set](minimum-weight-triangulation-of-a-planar-point-set.md)

## Proof depends on

- The forced gadget boundaries in Proposition 6.4, which make it possible to account separately for the gadgets and the intervening polygonal faces.
- The terminal choices and reduced-cost accounting in Lemmas 5.1–5.2, which allow the piece costs to be compared and added without introducing a state-dependent correction at shared terminals.
- [Minimum-weight triangulation of a simple polygon](minimum-weight-triangulation-of-a-simple-polygon.md), used for the piece costs and the faces outside the wires. The finite gadget cost comparisons are certified by interval arithmetic in §6.1.
- The Wire Lemma (Lemma 6.6) and the bit-loop and link lemmas (Lemmas 7.1–7.2), which control the propagation of the two terminal states.
- The clause and variable lemmas (Lemmas 7.3–7.5). The variable chains enforce agreement at clause entries, and the clause cost reaches its minimum exactly when one input is in state L. The clause gap in Lemma 7.4 gives the separation used in §8.

## Sources

- Wolfgang Mulzer and Günter Rote, [*Minimum-Weight Triangulation is NP-hard*](https://doi.org/10.1145/1346330.1346336) (2008), [revised technical report](https://arxiv.org/pdf/cs/0601002), §8, proof of Theorem 8.1, p. 28; Lemmas 5.1–5.2, pp. 12–15; Proposition 6.4, p. 19; §6.1 and Lemma 6.6, pp. 20–22; and Lemmas 7.1–7.5, pp. 23–28.
