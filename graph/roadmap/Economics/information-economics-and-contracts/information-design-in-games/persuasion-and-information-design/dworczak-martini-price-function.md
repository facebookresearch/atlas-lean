# Dworczak–Martini price-function verification

A distribution of posterior means is optimal exactly when a convex price function lies above the sender's payoff, touches it on the support, and is affine wherever the distribution pools states.

**Setting.** The posterior-mean persuasion problem on $[0,1]$ with prior $F$ and upper semicontinuous payoff $u$. A feasible $G$ is one of which $F$ is a mean-preserving spread.

**Theorem (Dworczak and Martini 2019).**

- If there is a continuous convex $p:[0,1]\to\mathbb R$ with

    $$
    p\ge u,\qquad \mathrm{supp}\,G\subseteq\{u=p\},\qquad \int_0^1p\,dG=\int_0^1p\,dF,
    $$

    then the feasible $G$ is optimal.
- If $u$ is Lipschitz continuous, every optimal $G$ admits such a $p$.

Given feasibility, the last condition holds if and only if $p$ is affine on each maximal interval on which $c_G<c_F$, the pooling intervals of $G$.

## Expansion

- Sufficiency: for any feasible $H$, $\int u\,dH\le\int p\,dH\le\int p\,dF=\int p\,dG=\int u\,dG$.
- Necessity: obtain $p$ as an optimal dual variable of the linear program and use complementary slackness.
- Integration by parts, $\int p\,d(F-G)=\int(c_F-c_G)\,dp'$, links the equality to affinity on pooling intervals.

## Depends on

- [Posterior-mean persuasion problem](posterior-mean-persuasion-problem.md)

## Proof depends on

- [Gentzkow–Kamenica posterior-mean persuasion via convex order](gentzkow-kamenica-posterior-mean.md)
- [Kolotilin linear persuasion duality](kolotilin-linear-persuasion-duality.md)

## Sources

- [Dworczak, P. and Martini, G. (2019). The Simple Economics of Optimal Persuasion. Journal of Political Economy 127, 1993–2048](https://doi.org/10.1086/701813)
