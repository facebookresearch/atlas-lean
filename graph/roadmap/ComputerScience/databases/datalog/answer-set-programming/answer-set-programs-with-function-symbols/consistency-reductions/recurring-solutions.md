# Recurring solutions of a tiling system

A tiling system is a tuple $\mathcal T=(T,H_I,V_I,t_0)$, where $T$ is a finite set of tiles, $H_I,V_I\subseteq T\times T$ are the horizontally and vertically incompatible ordered pairs, and $t_0\in T$ is a distinguished tile. A *recurring solution* of $\mathcal T$ is a [quadrant tiling](../../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $f:\mathbb N\times\mathbb N\to T$ satisfying both conditions:

1. For every $i,j\geq 0$, the pair $(f(i,j),f(i+1,j))$ is not in $H_I$ and $(f(i,j),f(i,j+1))$ is not in $V_I$.
2. For infinitely many $j\in\mathbb N$, $f(0,j)=t_0$.

## Depends on

- [The quadrant tiling problem](../../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) (its relations list allowed rather than forbidden pairs).

## Proof depends on

None; this is a definition.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3.2, Definition 2, p. 3388.
