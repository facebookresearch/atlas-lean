# Hedonic price equilibrium

Buyer, seller and contract types form subsets $X_0$, $Y_0$, $Z_0$ of complete separable metric spaces. Each is augmented by an isolated point standing for non-participation: $X = X_0 \cup \{\varnothing_X\}$, $Y = Y_0 \cup \{\varnothing_Y\}$ and $Z = Z_0 \cup \{\varnothing_Z\}$. Buyer $x$ has utility $u(x, z) \in \mathbb R \cup \{-\infty\}$ from contract $z$, and seller $y$ has cost $v(y, z) \in \mathbb R \cup \{+\infty\}$. The dummy agents can take only the null contract: $u(\varnothing_X, z) = 0$ if $z = \varnothing_Z$ and $-\infty$ otherwise, and likewise $v(\varnothing_Y, z) = 0$ or $+\infty$. The null contract is normalized by $u(x, \varnothing_Z) = 0 = v(y, \varnothing_Z)$. Finite nonnegative Borel measures $\mu_0$ on $X_0$ and $\nu_0$ on $Y_0$ give the type distributions. They are extended by $\mu = \mu_0 + (\nu_0(Y_0) + 1)\, \delta_{\varnothing_X}$ and $\nu = \nu_0 + (\mu_0(X_0) + 1)\, \delta_{\varnothing_Y}$, which have equal total mass, and renormalized to probability measures.

The source's standing hypotheses are the following.

- $u < \infty$ extends upper semicontinuously and $v > -\infty$ lower semicontinuously to the completions of $X \times Z$ and $Y \times Z$.
- For every pair $(x, y)$ the surplus $s(x, y) = \sup_{z \in Z} \big(u(x, z) - v(y, z)\big)$ is attained, and the set of maximizers is nonempty, compact and upper hemicontinuous in $(x, y)$.
- If $u$ or $-v$ is unbounded, there are $\bar q \in L^1(\mu)$ and $\bar r \in L^1(\nu)$, extending to real-valued lower semicontinuous functions on the completions, with

    $$\sup_{x \in \operatorname{cl} X} \big(u(x, z) - \bar q(x)\big) \le \inf_{y \in \operatorname{cl} Y} \big(v(y, z) + \bar r(y)\big)$$

    for every $z \in Z$, where $\operatorname{cl} X$ and $\operatorname{cl} Y$ are the completions and $u$, $v$, $\bar q$, $\bar r$ stand for their extensions there.

In the formulation used here, the semicontinuous extensions of $u$ and $v$ take values in $[-\infty,\infty]$ and are chosen jointly with $\bar q$ and $\bar r$ to satisfy this bound, even when $u$ and $-v$ are both bounded.

A *price* is a function $P : Z \to \mathbb R \cup \{\pm\infty\}$ with $P(\varnothing_Z) = 0$. It gives indirect utilities $U(x) = \sup_{z \in Z} \big(u(x, z) - P(z)\big)$ and $V(y) = \sup_{z \in Z} \big(P(z) - v(y, z)\big)$, with the conventions $(-\infty) - (-\infty) = -\infty$ and $\infty - \infty = -\infty$. An *assignment* is a nonnegative Borel measure $\alpha$ on $X \times Y \times Z$. A pair $(\alpha, P)$ is a *hedonic equilibrium* if the marginals of $\alpha$ on $X$ and $Y$ are $\mu$ and $\nu$, and if $U(x) = u(x, z) - P(z)$ and $V(y) = P(z) - v(y, z)$ for $\alpha$-almost every $(x, y, z)$ in the support of $\alpha$.

## Sources

- Pierre-André Chiappori, Robert J. McCann and Lars P. Nesheim, "Hedonic price equilibria, stable matching, and optimal transport: equivalence, topology, and uniqueness", Economic Theory (2010), Section 2.1, including the standing hypotheses and conditions (1)–(10). <https://doi.org/10.1007/s00199-009-0455-z>
