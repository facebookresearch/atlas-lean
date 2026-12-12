# Mirrlees approximate first best with unbounded likelihood ratios

With normal output noise the likelihood ratio is unbounded, so harsh punishments after very low output implement the first-best effort at a cost arbitrarily close to first best; the infimum need not be attained, and an optimal contract may fail to exist.

**Setting.** Output is $x=a+\sigma\varepsilon$ with $\varepsilon\sim N(0,1)$, $\sigma>0$ and effort $a\in[0,\overline{a}]$. The agent's utility is $u(s)-c(a)$ with $c$ strictly increasing, convex, differentiable, and $u:(\underline{s},\infty)\to\mathbb{R}$ strictly increasing, strictly concave, with $u(s)\to-\infty$ as $s\downarrow\underline{s}$. Reservation utility is $\bar U$; let $h=u^{-1}$. The principal is risk neutral.

**Theorem (Mirrlees 1999).**

1. For every target $a^*\in(0,\overline{a}]$ with $\bar U+c(a^*)$ in the range of $u$, and every $\epsilon>0$ there are $\hat{x}\in\mathbb{R}$ and $s_0>k>\underline{s}$ such that the step contract paying $s_0$ if $x\ge\hat{x}$ and $k$ if $x<\hat{x}$ makes $a^*$ optimal for the agent, gives utility at least $\bar U$, and has expected payment at most $h(\bar U+c(a^*))+\epsilon$.
2. Hence the second-best value equals the first-best value. If the first-best effort is unique and positive, no contract attains it, so no optimal contract exists.

## Expansion

- With punishment size $\Delta=u(s_0)-u(k)$ and $z=(\hat{x}-a^*)/\sigma$, choose $\Delta\phi(z)/\sigma=c'(a^*)$, which is the local incentive condition.
- As $z\to-\infty$ the expected utility loss $\Delta\Phi(z)$ is asymptotic to $c'(a^*)\sigma/|z|$ and vanishes, so $s_0\to h(\bar U+c(a^*))$.
- Check global optimality of $a^*$ using the ratio $\phi(z+(a^*-a)/\sigma)/\phi(z)$, which exceeds one for $a<a^*$ when $z$ is very negative.
- Attaining first-best cost requires a constant wage by strict concavity, and a constant wage induces $a=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Mirrlees (1999), The Theory of Moral Hazard and Unobservable Behaviour: Part I, Review of Economic Studies 66, 3–21](https://doi.org/10.1111/1467-937x.00075)
