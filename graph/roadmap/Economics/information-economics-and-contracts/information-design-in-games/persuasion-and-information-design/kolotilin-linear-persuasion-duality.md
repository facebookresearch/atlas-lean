# Kolotilin linear persuasion duality

Persuasion with posterior-mean payoffs is an infinite linear program whose dual minimizes the prior expectation of a convex majorant of the sender's payoff; strong duality and complementary slackness characterize optimal disclosure.

**Setting.** The posterior-mean persuasion problem on $[0,1]$ with prior $F$ and Lipschitz continuous payoff $u$. Let $\mathcal P$ be the set of continuous convex $p:[0,1]\to\mathbb R$ with $p\ge u$.

**Theorem (Kolotilin 2018).** Optimal solutions of both programs exist and

$$
\max\Big\{\int_0^1u\,dG:\ F\text{ is a mean-preserving spread of }G\Big\}=\min_{p\in\mathcal P}\int_0^1p\,dF .
$$

A feasible $G$ and $p\in\mathcal P$ are both optimal if and only if $\mathrm{supp}\,G\subseteq\{u=p\}$ and $p$ is affine on every interval on which $c_G<c_F$.

**Remark.** Weak duality is immediate: $\int u\,dG\le\int p\,dG\le\int p\,dF$ by convex order. Kolotilin uses the dual to derive comparative statics of optimal disclosure in the distribution of a privately informed receiver's types.

## Expansion

- Write the primal over $c_G$ using the convex-order constraint from the posterior-mean characterization.
- Establish strong duality by compactness of feasible $G$ in the weak topology and a separation argument.
- Derive complementary slackness from equality in both weak-duality inequalities.

## Depends on

- [Posterior-mean persuasion problem](posterior-mean-persuasion-problem.md)

## Proof depends on

- [Gentzkow–Kamenica posterior-mean persuasion via convex order](gentzkow-kamenica-posterior-mean.md)

## Sources

- [Kolotilin, A. (2018). Optimal information disclosure: A linear programming approach. Theoretical Economics 13, 607–635](https://doi.org/10.3982/te1805)
