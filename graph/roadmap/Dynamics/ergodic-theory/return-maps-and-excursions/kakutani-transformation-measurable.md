# Measurability of the Kakutani transformation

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

The map $S_h:Y_h\to Y_h$ is measurable.

## Expansion

- Define $E_k=\{y\in Y:h(y)=k\}$ for $k\in\{1,2,\ldots\}\cup\{\infty\}$ (Paulin, 2026–27, correction of Exercise E.18(1), p. 76).
- Prove that $E_k\times\{j\}$ is measurable for finite $k\ge1$ and $0\le j<k$ (Paulin, 2026–27, correction of Exercise E.18(1), p. 76).
- Prove that the restriction of $S_h$ to $E_k\times\{j\}$ is measurable for finite $k\ge1$ and $0\le j<k$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(1), p. 76).
- Prove that the restriction of $S_h$ to $E_\infty\times\{j\}$ is measurable for every $j\in\mathbb N$ (not covered in Paulin, 2026–27, correction of Exercise E.18(1), p. 76).
- Prove that the sets $E_k\times\{j\}$, for $k\in\{1,2,\ldots\}\cup\{\infty\}$ and $0\le j<k$, form a countable measurable partition of $Y_h$ (not covered in Paulin, 2026–27, correction of Exercise E.18(1), p. 76).
- Prove that for every measurable $C\subseteq Y_h$, $S_h^{-1}(C)$ is the union of its intersections with the measurable partition pieces (Paulin, 2026–27, correction of Exercise E.18(1), p. 76).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 course notes, preliminary 2026–27 version, [course notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf): Exercise E.18(1), pp. 68–69; correction of Exercise E.18(1)–(2), pp. 76–77.
