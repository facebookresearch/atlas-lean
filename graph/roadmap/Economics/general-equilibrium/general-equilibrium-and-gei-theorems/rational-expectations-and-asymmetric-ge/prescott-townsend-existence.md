# Prescott-Townsend existence with private information

Competitive equilibria exist in private-information economies whose commodities are lotteries over incentive-compatible contracts, because lottery consumption sets are compact convex polytopes and expected utility is linear in lotteries.

**Setting.** Work in an incentive-constrained lottery economy with types $\theta\in\Theta$, admissible lottery sets $X_\theta$ and utilities $U_\theta$. Commodity prices $r\in\mathbb{R}^L_+\setminus\{0\}$ value each outcome by its net resource use, giving the budget set

$$
B_\theta(r)=\Big\{x\in X_\theta:\sum_{a,q,c}x(a,q,c)\,r\cdot(c-q)\le 0\Big\}.
$$

Assume survival: for every $\theta$ there is $x\in X_\theta$ with strictly negative expected net resource use in every good. Also assume every lottery maximizing $U_\theta$ on all of $X_\theta$ has strictly positive expected net resource use in every good, so no type can reach satiation on a budget at a nonzero nonnegative resource price.

**Theorem (Prescott and Townsend 1984).** There exist $r\in\mathbb{R}^L_+\setminus\{0\}$ and a feasible allocation $(x_\theta)$ such that each $x_\theta$ maximizes $U_\theta$ on $B_\theta(r)$, and the aggregate resource inequality holds with $r\cdot\sum_\theta\lambda_\theta\sum_{a,q,c}x_\theta(a,q,c)(c-q)=0$. Equivalently, the lottery prices $p(a,q,c)=r\cdot(c-q)$ and this allocation form a competitive equilibrium in which intermediaries earn zero profit.

## Expansion

- Show each $B_\theta(r)$ is nonempty, compact and convex, and, by survival, continuous in $r$ on the simplex of commodity prices.
- Since $U_\theta$ is linear, the demand correspondence is upper hemicontinuous with nonempty convex values (Berge).
- Apply the Gale-Nikaido-Debreu lemma to the aggregate excess resource-use correspondence to obtain $r$ with no excess demand.
- Use LP duality on the cone $Y$ to show lottery prices $r\cdot(c-q)$ give zero maximal profit, translating to the lottery-price equilibrium.

## Depends on

- [Incentive-constrained lottery economy](incentive-constrained-lottery-economy.md)

## Proof depends on

None.

## Sources

- Prescott, E. C. and Townsend, R. M. (1984). [General competitive analysis in an economy with private information, *International Economic Review* 25(1), 1-20](https://doi.org/10.2307/2648863).
