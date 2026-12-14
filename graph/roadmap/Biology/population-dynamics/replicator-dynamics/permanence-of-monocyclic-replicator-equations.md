# Permanence of monocyclic replicator equations

Let $A$ be a real $n \times n$ matrix and consider the replicator equation $\dot x_i = x_i\bigl((Ax)_i - x \cdot Ax\bigr)$ on the simplex $S_n$, whose [solutions](is-solution.md) and [rest points](is-rest-point.md) are those of the replicator equation with fitness $x \mapsto Ax$. Suppose that $A$ is monocyclic: $a_{ii} = 0$, $a_{ij} > 0$ if $i = j + 1 \pmod n$, and $a_{ij} \le 0$ otherwise. Then the replicator equation is [permanent](permanence-of-the-replicator-equation.md) if and only if there is a rest point $z$ in the interior of $S_n$ with $z^{\mathsf T}Az > 0$.

## Remarks

The source's claims beyond the statement above. Before Theorem 6, of monocyclic matrices: "this implies the existence of a heteroclinic cycle along the edges $1 \to 2 \to \cdots \to n \to 1$ which is attracting within $\operatorname{bd} S_n$. The necessary and sufficient conditions for permanence contained in the previous two theorems coincide." The two theorems are Theorem 4, whose sign condition is on the [sign conditions page](sign-conditions-at-the-interior-rest-point-of-a-permanent-replicator-equation.md), and the [average Lyapunov criterion](average-lyapunov-criterion-for-permanence-of-the-replicator-equation.md).

## Depends on

- [Permanence of the replicator equation](permanence-of-the-replicator-equation.md)
- [Rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Sign conditions at the interior rest point of a permanent replicator equation](sign-conditions-at-the-interior-rest-point-of-a-permanent-replicator-equation.md)
- [Average Lyapunov criterion for permanence of the replicator equation](average-lyapunov-criterion-for-permanence-of-the-replicator-equation.md)

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Section 2.5, Theorem 6 (citing Hofbauer and Sigmund 1988).
