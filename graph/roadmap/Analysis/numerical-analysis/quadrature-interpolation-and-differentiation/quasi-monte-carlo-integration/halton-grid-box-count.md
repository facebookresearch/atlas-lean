# Halton counts in boxes with grid endpoints

Let $d\ge2$ and $n\ge1$ be integers. Use the first $n$ Halton points $x_1,\ldots,x_n$, starting with the origin, in pairwise coprime integer bases $b_1,\ldots,b_d\ge2$. For integers $a_j\ge0$ and $0\le c_j<c'_j\le b_j^{a_j}$ put

$$
J=\prod_{j=1}^d[c_j b_j^{-a_j},c'_j b_j^{-a_j}),\qquad
M=\prod_{j=1}^d b_j^{a_j},\qquad L=\prod_{j=1}^d(c'_j-c_j).
$$

The count $A=\#\{1\le i\le n:x_i\in J\}$ satisfies $|A-nL/M|\le L$. If $n<M$, then $A\le L$.

## Depends on

- [Halton sequence](halton-sequence.md)

## Proof depends on

- [Radical inverse in a grid interval](radical-inverse-cell.md)
- [Chinese remainder theorem for pairwise comaximal ideals, applied in the integers](../../../../RingTheory/commutative-rings/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Sources

- H. Faure and C. Lemieux, [*Low-discrepancy sequences: Atanassov’s methods revisited*](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf), Math. Comput. Simulation 132 (2017), 236–256, in-press version, §§1–2, pp. 2–3, Lemma 1 with the Halton parameter $t=0$.
