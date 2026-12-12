# Unambiguous preference relation

The unambiguous preference derived from a preference over acts keeps only those rankings that survive every mixture with a common third act, separating the perceived ambiguity in a choice problem from the decision maker's attitude toward it.

**Setting.** Let $S$ be a state space with an algebra $\Sigma$, let $X$ be a convex subset of a vector space (for instance simple lotteries over prizes), and let $\mathcal{F}$ be the set of simple $\Sigma$-measurable acts $f:S\to X$, mixed pointwise: $(\alpha f+(1-\alpha)h)(s)=\alpha f(s)+(1-\alpha)h(s)$. Let $\succsim$ be a binary relation on $\mathcal{F}$.

**Definition (Unambiguous preference).** For $f,g\in\mathcal{F}$, $f$ is unambiguously preferred to $g$, written $f\succsim^{*}g$, if

$$
\alpha f+(1-\alpha)h\succsim\alpha g+(1-\alpha)h\quad\text{for all }h\in\mathcal{F}\text{ and all }\alpha\in(0,1].
$$

**Conventions.** Taking $\alpha=1$ shows $f\succsim^{*}g$ implies $f\succsim g$. If $\succsim$ is a weak order, $\succsim^{*}$ is reflexive and transitive but typically incomplete. When $\succsim$ is a weak order that is monotone, Archimedean-continuous, nondegenerate and satisfies independence for mixtures with constant acts, there are a nonconstant affine $u:X\to\mathbb{R}$ and a unique nonempty weak*-compact convex set $C$ of finitely additive probabilities with

$$
f\succsim^{*}g\iff\int u(f)\,dp\ge\int u(g)\,dp\quad\text{for all }p\in C.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [Ghirardato, Maccheroni and Marinacci (2004), Differentiating ambiguity and ambiguity attitude, Journal of Economic Theory 118](https://doi.org/10.1016/j.jet.2003.12.004)
