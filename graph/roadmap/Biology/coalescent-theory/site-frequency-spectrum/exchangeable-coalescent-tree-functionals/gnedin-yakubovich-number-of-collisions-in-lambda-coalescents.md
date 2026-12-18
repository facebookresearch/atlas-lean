# Gnedin-Yakubovich limit laws for the number of collisions in Lambda-coalescents

If $\Lambda([0,x])$ behaves like $Ax^\alpha$ near $0$ with $0 \lt \alpha \lt 1$, the number of collisions needed to merge $n$ blocks is about $(1-\alpha)n$, with completely asymmetric $(2-\alpha)$-stable fluctuations.

Let $\Lambda$ be a probability measure on $[0,1]$ such that $\Lambda([0,x]) = Ax^{\alpha} + O(x^{\alpha+\varsigma})$ as $x \downarrow 0$, where $0 \lt \alpha \lt 1$, $A \gt 0$ and $\varsigma \gt \max\{(2-\alpha)^2/(5-5\alpha+\alpha^2),\ 1-\alpha\}$. Let $C_n$ be the number of collision events of the $\Lambda$-coalescent started from $n$ blocks before it reaches a single block.

**Theorem (Gnedin and Yakubovich, 2007).** $C_n/n \to 1-\alpha$, and

$$
\frac{C_n - (1-\alpha)n}{(1-\alpha)\,n^{1/(2-\alpha)}} \xrightarrow{\ d\ } S_{2-\alpha}, \qquad \mathbb E\bigl[e^{iuS_{2-\alpha}}\bigr] = \exp\Bigl(-e^{-i\pi\alpha\operatorname{sign}(u)/2}\,|u|^{2-\alpha}\Bigr).
$$

The hypothesis holds with $\varsigma = 1$ for every $\alpha \in (0,1)$, for instance for the $\mathrm{Beta}(\alpha, b)$ laws. The limit is a completely asymmetric stable law of index $2-\alpha \in (1,2)$.

## Depends on

- [Pitman's merger rate](../../coalescents/merger-rate.md)
- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)

## Proof depends on

- [Total merger rate of a Λ-coalescent](../../coalescents/total-merger-rate.md)
- [Stable law lies in its own domain of attraction](../../../../Probability/infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/in-domain-of-attraction-self.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The jump chain of the block count with transition probabilities $\lambda_{b,j}/\lambda_b$ and the total rates under the power-law hypothesis.
2. Sandwiching the decrements of the jump chain between processes with stationary decrements in the range $n \ge b \ge n^{\upsilon}$, with renewal limits giving $C_n \sim (1-\alpha)n$.
3. A stable renewal limit theorem for the number of steps and control of the remaining range, giving the $(2-\alpha)$-stable limit.

## Sources

- [Gnedin and Yakubovich, *On the Number of Collisions in Lambda-Coalescents*, Electronic Journal of Probability (2007)](https://doi.org/10.1214/EJP.v12-464)
