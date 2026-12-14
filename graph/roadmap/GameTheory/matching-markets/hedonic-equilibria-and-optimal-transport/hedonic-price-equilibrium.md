# Hedonic price equilibrium

Buyer, seller and contract types form separable metric spaces $X$, $Y$ and $Z$ with their Borel $\sigma$-algebras, each with an isolated point standing for non-participation: $\varnothing_X$, $\varnothing_Y$ and the null contract $\varnothing_Z$. Buyer $x$ has utility $u(x, z) \in [-\infty, \infty)$ from contract $z$, and seller $y$ has cost $v(y, z) \in (-\infty, \infty]$. The dummy agents can take only the null contract: $u(\varnothing_X, z) = 0$ if $z = \varnothing_Z$ and $-\infty$ otherwise, and likewise $v(\varnothing_Y, z) = 0$ or $+\infty$. The null contract is normalized by $u(x, \varnothing_Z) = 0 = v(y, \varnothing_Z)$. Finite Borel measures $\mu_0$ on $X$ and $\nu_0$ on $Y$, without mass at $\varnothing_X$ and $\varnothing_Y$, give the type distributions. They are extended to the probability measures $\mu = c^{-1}\big(\mu_0 + (\nu_0(Y) + 1)\, \delta_{\varnothing_X}\big)$ and $\nu = c^{-1}\big(\nu_0 + (\mu_0(X) + 1)\, \delta_{\varnothing_Y}\big)$, where $c = \mu_0(X) + \nu_0(Y) + 1$.

The model's standing hypotheses are the following.

- For every pair $(x, y)$ the surplus $\sup_{z \in Z} \big(u(x, z) - v(y, z)\big)$ is attained, and the set of maximizers is compact and depends upper hemicontinuously on $(x, y)$.
- There are an upper semicontinuous extension $\bar u$ of $u$ and a lower semicontinuous extension $\bar v$ of $v$, with values in $[-\infty, \infty]$, to $\overline X \times \overline Z$ and $\overline Y \times \overline Z$, where $\overline X$, $\overline Y$, $\overline Z$ are the completions, and real-valued lower semicontinuous functions $\bar q$ on $\overline X$ and $\bar r$ on $\overline Y$, integrable on $X$ for $\mu$ and on $Y$ for $\nu$, with

    $$\sup_{x \in \overline X} \big(\bar u(x, z) - \bar q(x)\big) \le \inf_{y \in \overline Y} \big(\bar v(y, z) + \bar r(y)\big)$$

    for every $z \in Z$.

A *price* is a function $P : Z \to \mathbb R \cup \{\pm\infty\}$ with $P(\varnothing_Z) = 0$. It gives indirect utilities $U(x) = \sup_{z \in Z} \big(u(x, z) - P(z)\big)$ and $V(y) = \sup_{z \in Z} \big(P(z) - v(y, z)\big)$, with the conventions $(-\infty) - (-\infty) = -\infty$ and $\infty - \infty = -\infty$. An *assignment* is a nonnegative Borel measure $\alpha$ on $X \times Y \times Z$. A pair $(\alpha, P)$ is a *hedonic equilibrium* if the marginals of $\alpha$ on $X$ and $Y$ are $\mu$ and $\nu$, and if $U(x) = u(x, z) - P(z)$ and $V(y) = P(z) - v(y, z)$ for $\alpha$-almost every $(x, y, z)$ in the support of $\alpha$.

## Sources

- Pierre-André Chiappori, Robert J. McCann and Lars P. Nesheim, "Hedonic price equilibria, stable matching, and optimal transport: equivalence, topology, and uniqueness", Economic Theory (2010), Section 2.1, including the standing hypotheses and conditions (1)–(10). The source takes the types in subsets of complete separable metric spaces, each augmented by an isolated point, states the compactness and upper hemicontinuity of the maximizers only when $u$ or $v$ is discontinuous or $Z$ is not compact, and states the integrability hypothesis only when $u$ or $-v$ is unbounded; the encoding by separable metric spaces with open singletons, the choice of extensions and the unconditional forms of these hypotheses are introduced here. <https://doi.org/10.1007/s00199-009-0455-z>
