# Sion’s minimax theorem

Let $X,Y$ be nonempty compact convex subsets of real topological vector spaces $E,F$, and $f:E\times F\to\mathbb R$. For fixed $y\in Y$ assume $f(\cdot,y)$ is lower semicontinuous with convex sublevel sets on $X$; for fixed $x\in X$ assume $f(x,\cdot)$ is upper semicontinuous with convex superlevel sets on $Y$. Then there exist $a\in X$ and $b\in Y$ such that $f(a,y)\le f(x,b)$ for all $x\in X$ and $y\in Y$.

## Idea

Putting one variable at its saddle value shows that neither player can improve by changing their own choice alone. Compactness is what allows the optimal choices to be attained.

## Statements

- [A saddle point for a semicontinuous payoff](a-saddle-point-for-a-semicontinuous-payoff.md) (`Sion.exists_isSaddlePointOn`)
