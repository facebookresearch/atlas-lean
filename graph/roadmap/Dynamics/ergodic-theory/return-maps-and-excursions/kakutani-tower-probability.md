# The invariant probability of a Kakutani tower

Let $(Y,\mathcal B,P,S)$ be an invertible, bimeasurable, probability-preserving system. Let $h:Y\to\{1,2,\ldots\}\cup\{\infty\}$ be [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) with $\int_Y h\,dP<\infty$. Set $\mathbb N=\{0,1,\ldots\}$ and

$$
Y_h=\{(y,j)\in Y\times\mathbb N:j<h(y)\},
$$

with the trace of the product $\sigma$-algebra. Define

$$
S_h(y,j)=
\begin{cases}
(y,j+1),&j+1<h(y),\\
(Sy,0),&\text{otherwise}.
\end{cases}
$$

There is exactly one $S_h$-invariant probability $Q_h$ on $Y_h$ whose [conditional level-zero law](return-clock-and-section-law.md) is $P$, identifying $(y,0)$ with $y$. Writing $c=\int_Y h\,dP$, this probability satisfies, for every measurable $D\subseteq Y_h$,

$$
Q_h(D)=\frac1c\int_Y\sum_{0\le j<h(y)}1_D(y,j)\,dP(y),
$$

where $1_D$ is the indicator of $D$. In particular, $Q_h(Y\times\{0\})=1/c$.

## Expansion

- Prove that $1\le c<\infty$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $P(\{y:h(y)=\infty\})=0$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $\sum_{k\ge1}kP(\{y:h(y)=k\})=c$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that for every $j\in\mathbb N$, $(S_h)^j$ restricts to a bijection from $\{y:j<h(y)<\infty\}\times\{0\}$ onto $\{(y,j):j<h(y)<\infty\}$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Define $M(D)=\int_Y\sum_{0\le j<h(y)}1_D(y,j)\,dP(y)$ for measurable $D\subseteq Y_h$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $M$ is countably additive on pairwise disjoint measurable subsets of $Y_h$ (not covered in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $M(Y_h)=c$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $M(B\times\{0\})=P(B)$ for every measurable $B\subseteq Y$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $M(S_h(B\times\{j\}))=M(B\times\{j\})$ for finite $k\ge1$, measurable $B\subseteq\{h=k\}$, and $0\le j<k-1$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that $M(S_h(B\times\{k-1\}))=M(B\times\{k-1\})$ for finite $k\ge1$ and measurable $B\subseteq\{h=k\}$ (Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that every $S_h$-invariant probability $R$ with conditional level-zero law $P$ satisfies $R(B\times\{j\})=R(Y\times\{0\})P(B)$ for finite $k\ge1$, measurable $B\subseteq\{h=k\}$, and $0\le j<k$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that such a probability $R$ gives zero mass to $\{h=\infty\}\times\mathbb N$ (not covered in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that such an invariant probability $R$ satisfies $cR(Y\times\{0\})=1$ (not covered in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that two finite measures vanishing on $\{h=\infty\}\times\mathbb N$ agree if they agree on every measurable subset of every finite-height cell $\{h=k\}\times\{j\}$ (not covered in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [First-return map, invariant section law and sweep](return-clock-and-section-law.md)

## Proof depends on

- [Measurability of the Kakutani transformation](kakutani-transformation-measurable.md)

## Sources

Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 course notes, preliminary 2026–27 version, [course notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf): Exercise E.18(2), p. 69; correction of Exercise E.18(2), p. 77.
