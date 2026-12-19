# Ergodicity of a Kakutani tower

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

Fix $Q_h$ [given by the invariant-probability theorem](kakutani-tower-probability.md). If $S$ is ergodic for $P$, then $S_h$ is ergodic for $Q_h$.

## Expansion

- Define $B_D=\bigcup_{k\ge1}\bigcup_{0\le j<k}\{y\in Y:h(y)=k,\ (y,j)\in D\}$ for a measurable set $D\subseteq Y_h$ invariant under $S_h$ (Paulin, 2026–27, correction of Exercise E.18(3), p. 77).
- Prove that $P(B_D)>0$ whenever $Q_h(D)>0$ (Paulin, 2026–27, correction of Exercise E.18(3), p. 77).
- Prove that $B_D$ is invariant under $S$ modulo a $P$-null set (stated without proof in Paulin, 2026–27, correction of Exercise E.18(3), p. 77).
- Prove that $Q_h(D)=1$ whenever $P(B_D)=1$ (Paulin, 2026–27, correction of Exercise E.18(3), p. 77).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The invariant probability of a Kakutani tower](kakutani-tower-probability.md)

## Proof depends on

- [Measurability of the Kakutani transformation](kakutani-transformation-measurable.md)
- [The invariant probability of a Kakutani tower](kakutani-tower-probability.md)

## Sources

Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 course notes, preliminary 2026–27 version, [course notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf): Exercise E.18(3), p. 69; correction of Exercise E.18(3), p. 77.
