# Fluid limit of advantage and founder genome mass

This page concerns a large biparental Moran population in which a Mendelian allele lowers the death weight of its carriers. It describes how the fraction of advantaged individuals and the genome mass descending from the initially advantaged ancestors evolve over order $N$ steps as the population size $N$ grows.

**Model.** $N$ haploid hermaphroditic individuals. At each step two parents (mother and father) are drawn uniformly with replacement and produce one offspring, which replaces an individual chosen with probability proportional to its death weight: $1$ for advantaged individuals and $1 + s$ ($s > 0$) for others. At every locus the offspring inherits the allele of a uniformly chosen parent; the advantage is the mother's allele at the selected locus. Initially $Y_0 = \lfloor aN \rfloor$ individuals are advantaged, with $a \in (0,1)$. Given the pedigree, $W_n(i, j)$ is the probability that a gene of individual $i$ at time $n$ (after $n$ steps) at an unlinked locus descends from ancestor $j$ at time $0$. Let $\mathcal Y_n$ be the set and $Y_n$ the number of advantaged individuals at time $n$, and

$$U_n = \sum_{l \in \mathcal Y_n}\sum_{l' \in \mathcal Y_0} W_n(l, l'), \qquad V_n = \sum_{l \notin \mathcal Y_n}\sum_{l' \in \mathcal Y_0} W_n(l, l')$$

the genome mass from initially advantaged ancestors carried by advantaged and by disadvantaged individuals.

**Limit dynamics.** Write $D(y) = y + (1+s)(1-y)$ for the mean death weight. Let $z_t = (y_t, u_t, v_t)_{t \ge 0}$ be the unique solution, started from $z_0 = (a, a, 0)$, of

$$y' = \frac{s\,y(1-y)}{D(y)}, \qquad u' = \frac u2 + \frac{u+v}{2}\,y - \frac{u}{D(y)}, \qquad v' = \frac v2 + \frac{u+v}{2}\,(1-y) - \frac{(1+s)\,v}{D(y)}$$

(the source's (2.11)): $y_t$ is the limiting fraction of advantaged individuals, and $u_t$, $v_t$ are the limiting genome masses, per individual of the population, that descend from the initially advantaged ancestors and are carried by advantaged, respectively disadvantaged, individuals (the limits of $U_{\lfloor Nt\rfloor}/N$ and $V_{\lfloor Nt\rfloor}/N$). Explicitly (the source's (2.12)), with $F(x) = x^{1+s}/(1-x)$, which maps $[0,1)$ onto $[0,\infty)$,

$$y_t = F^{-1}\Bigl(\frac{a^{1+s}}{1-a}\, e^{st}\Bigr), \qquad I_t = \int_a^{y_t} \frac{(1-x)^{\frac{1}{2s}}}{x^{\frac{1+s}{2s}}}\Bigl(\frac12 + \frac{1}{2s}\,\frac{1}{1-x}\Bigr)dx, \qquad C_a = \frac{a^{\frac{1+s}{2s}}}{(1-a)^{\frac{1}{2s}}},$$

$$u_t = y_t\, C_a\left[\frac{(1-y_t)^{\frac{1}{2s}}}{y_t^{\frac{1+s}{2s}}} + I_t\right], \qquad v_t = (1 - y_t)\, C_a\, I_t .$$

**Theorem.** Let $Y_0 = \lfloor aN \rfloor$. For $a \in (0,1)$ and every $c > 0$, $\sup_{t \le c}\bigl\|(Y_{\lfloor Nt\rfloor}, U_{\lfloor Nt\rfloor}, V_{\lfloor Nt\rfloor})/N - (y_t, u_t, v_t)\bigr\| \to 0$ in probability as $N \to \infty$, with $(y_t, u_t, v_t)$ as above and $\|\cdot\|$ the Euclidean norm on $\mathbb R^3$.

## Proof idea

Each event moves $O(1)$ genome mass between the advantaged and disadvantaged pools: a new advantaged offspring inherits half its genome from each parent, and deaths remove mass in proportion to the current pool composition. These increments average out, giving the ODE limit by a fluid-limit argument.

## Sources

- C. Coron and Y. Le Jan, "Genetic contribution of advantaged ancestors in the biparental Moran model–finite selection", Journal of Applied Probability (2026), 1–18, <https://doi.org/10.1017/jpr.2026.10137>. Numbering as in the preprint arXiv:2502.01178v3, <https://arxiv.org/abs/2502.01178v3>: Theorem 1.1.
