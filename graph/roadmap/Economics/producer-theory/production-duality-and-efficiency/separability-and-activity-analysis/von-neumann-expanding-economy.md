# Von Neumann expanding economy theorem

In von Neumann's linear model of production, there exist activity intensities, prices and a common factor that is both the balanced growth factor and the interest factor, with no process earning positive profit and overproduced goods free.

**Setting.** Let $A,B\in\mathbb{R}^{m\times n}_+$ be input and output matrices for $n\ge1$ processes and $m\ge1$ goods, with $A+B$ entrywise strictly positive. Every process consumes at least one good (each column of $A$ has positive sum), and every good is produced by at least one process (each row of $B$ has positive sum).

**Theorem (von Neumann 1945).** There exist $x\in\mathbb{R}^n_+\setminus\{0\}$, $p\in\mathbb{R}^m_+\setminus\{0\}$ and $\alpha>0$ such that

$$
Bx\ge\alpha Ax,\qquad p^\top B\le\alpha\,p^\top A,\qquad p^\top Bx>0.
$$

Consequently $p^\top Bx=\alpha\,p^\top Ax$; goods with $(Bx)_i>\alpha(Ax)_i$ have $p_i=0$; processes with $(p^\top B)_j<\alpha(p^\top A)_j$ have $x_j=0$. The factor $\alpha$ is unique: it equals both the maximal balanced growth factor and the minimal interest factor.

## Expansion

- Define the maximal growth factor $\alpha^*=\max_x\min_{i:(Ax)_i>0}(Bx)_i/(Ax)_i$ over normalized intensities $x$; $Ax\ne0$ for each of them, but single coordinates of $Ax$ can vanish.
- Apply the minimax theorem to the matrix game with payoff $B-\alpha^*A$ to obtain prices with $p^\top(B-\alpha^*A)\le 0$.
- Use $A+B\gg 0$ to show $p^\top Bx>0$ and that any admissible factor must equal $\alpha^*$; complementary slackness follows from $p^\top(B-\alpha A)x=0$.

## Depends on

- [Linear activity analysis and DEA technology](activity-analysis-dea-technology.md)

## Proof depends on

None.

## Sources

- von Neumann (1945), A model of general economic equilibrium, Review of Economic Studies 13(1), 1-9: [doi:10.2307/2296111](https://doi.org/10.2307/2296111)
