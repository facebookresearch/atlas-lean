# Simon-Zame existence with endogenous sharing rules

Simon and Zame show that discontinuities in games often reflect an indeterminate sharing rule at ties: if payoffs are given only as an upper hemicontinuous convex-valued correspondence, some selection yields a game with a mixed equilibrium.

**Setting.** Let $N=\{1,\dots,n\}$, let each $S_i$ be a nonempty compact metric space, $S=\prod_iS_i$, and let $\Sigma_i$ be the Borel probability measures on $S_i$. Let $Q:S\rightrightarrows\mathbb{R}^n$ be a bounded, upper hemicontinuous correspondence with nonempty compact convex values. A sharing rule is a Borel measurable selection $q:S\to\mathbb{R}^n$ of $Q$; it defines the game $G_q$ with strategy sets $S_i$ and payoffs $q_i$.

**Theorem (Simon–Zame 1990).** There exist a sharing rule $q$ and a mixed profile $\mu=(\mu_1,\dots,\mu_n)\in\prod_i\Sigma_i$ that is a Nash equilibrium of $G_q$: for every $i$ and every $s_i'\in S_i$

$$
\int_Sq_i\,d(\mu_1\otimes\cdots\otimes\mu_n)\ge\int_{S_{-i}}q_i(s_i',s_{-i})\,d\mu_{-i}(s_{-i}).
$$

Here $\mu_{-i}$ is the product of the opponents' measures. When $Q$ is single-valued it is a continuous function and the result reduces to Glicksberg's theorem.

## Expansion

- Approximate each $S_i$ by an increasing sequence of finite sets with dense union, fix any Borel selection, and take mixed equilibria $\mu^k$ of the finite games.
- Extract weak limits of $\mu^k$ and of the vector measures $q^k\,d\mu^k$, which are absolutely continuous with respect to the product measure in the limit.
- Use upper hemicontinuity and convexity of $Q$ to show the limiting density is almost everywhere a selection of $Q$, and modify it on a null set to obtain a Borel sharing rule for which the limit profile is an equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Simon, L. K., and Zame, W. R. (1990). Discontinuous games and endogenous sharing rules. Econometrica 58, 861-872](https://doi.org/10.2307/2938353)
