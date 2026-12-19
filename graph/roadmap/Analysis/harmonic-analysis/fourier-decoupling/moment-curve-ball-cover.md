# Ball covers for moment-curve decoupling

Fix an integer $n\ge 2$, a scale $0<\delta\le 1$ and real numbers $s\le r$. Write $B^r$ for a Euclidean ball in $\mathbb R^n$ of radius $\delta^{-r}$.

A finitely overlapping cover $\mathcal B_s(B^r)$ at scale $s$ is a finite nonempty family of balls $B^s$ of radius $\delta^{-s}$ with

$$
B^r\subseteq\bigcup_{B^s\in\mathcal B_s(B^r)} B^s,
\qquad
\bigl|\{B^s\in\mathcal B_s(B^r): x\in B^s\}\bigr|\le C
\quad(x\in\mathbb R^n).
$$

Here $C$ bounds the number of balls through any point independently of $\delta$ and the ball being covered. The cover is part of the data. At $s=r$ the one-ball choice is $\mathcal B_r(B^r)=\{B^r\}$.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): use Euclidean distance.
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md): the overlap count.
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the radii.

## Proof depends on

None.

## Sources

- J. Bourgain, C. Demeter and L. Guth, [*Proof of the main conjecture in Vinogradov's mean value theorem for degrees higher than three*](https://arxiv.org/pdf/1512.01565v3#page=17), §2, p. 3 (uniform constants and cardinality), and §8, p. 17 (the cover and equal-scale notation before Theorem 8.3). The singleton specifies the cover for the displayed equal-scale value. The [arXiv listing](https://arxiv.org/abs/1512.01565v3), read 19 December 2026, identifies v3 of 1 April 2016 as the final version accepted for the Annals of Mathematics.
