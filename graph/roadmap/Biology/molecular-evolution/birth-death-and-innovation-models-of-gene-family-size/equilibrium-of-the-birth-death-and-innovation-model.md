# Equilibrium of the birth, death and innovation model

Fix a maximal family size $N \ge 2$. Let $f_i(t)$ be the number of gene (or protein-domain) families with exactly $i$ members, $1 \le i \le N$. A family of size $i$ gains a member (duplication, "birth") at rate $\lambda_i > 0$ for $1 \le i \le N-1$ and loses one ("death") at rate $\delta_i > 0$ for $1 \le i \le N$; a family of size $1$ that loses its member disappears, and new singleton families arise ("innovation") at a constant rate $\nu > 0$. The **master birth, death and innovation model (BDIM)** is the linear system

$$\begin{aligned}
\dot f_1 &= -(\lambda_1 + \delta_1) f_1 + \delta_2 f_2 + \nu,\\
\dot f_i &= \lambda_{i-1} f_{i-1} - (\lambda_i + \delta_i) f_i + \delta_{i+1} f_{i+1}, \qquad 1 < i < N,\\
\dot f_N &= \lambda_{N-1} f_{N-1} - \delta_N f_N.
\end{aligned}$$

A [solution](../origination-fixation-dynamics/is-solution.md) is a function $t \mapsto (f_1(t), \dots, f_N(t))$ that satisfies the system at every $t \ge 0$ (with one-sided derivatives at $t = 0$). The **simple BDIM** is the special case $\lambda_i = \lambda i$, $\delta_i = \delta i$ with $\lambda, \delta > 0$ (each member duplicates and is lost independently at per-member rates $\lambda, \delta$).

**Proposition (master BDIM).** Let

$$f^{\mathrm{eq}}_i = \frac{\nu}{\delta_i} \prod_{j=1}^{i-1} \frac{\lambda_j}{\delta_j} \quad (1 \le i \le N), \qquad F_{\mathrm{eq}} = \sum_{i=1}^N f^{\mathrm{eq}}_i, \qquad c = \Big(F_{\mathrm{eq}} \sum_{k=1}^N \frac{1}{\delta_k f^{\mathrm{eq}}_k}\Big)^{-1}.$$

1. $f^{\mathrm{eq}}$ is an equilibrium, and it is the only one: every $g$ at which the [right-hand side](../origination-fixation-dynamics/bdim-field.md) vanishes for $1 \le i \le N$ has $g_i = f^{\mathrm{eq}}_i$.
2. $f^{\mathrm{eq}}_1 = \nu/\delta_1$, $f^{\mathrm{eq}}_i > 0$ for $1 \le i \le N$, and $F_{\mathrm{eq}} = \nu \sum_{i=1}^{N} \frac{1}{\delta_i} \prod_{j=1}^{i-1} \frac{\lambda_j}{\delta_j}$.
3. For every solution, the total number of families $F = \sum_i f_i$ obeys $\dot F = \nu - \delta_1 f_1$ for $t \ge 0$.
4. The equilibrium is globally exponentially stable: $c > 0$, every solution satisfies

    $$\sum_{i=1}^N \frac{(f_i(t) - f^{\mathrm{eq}}_i)^2}{f^{\mathrm{eq}}_i} \le e^{-2ct} \sum_{i=1}^N \frac{(f_i(0) - f^{\mathrm{eq}}_i)^2}{f^{\mathrm{eq}}_i} \qquad (t \ge 0),$$

    there is a constant $K$ with $|f_i(t) - f^{\mathrm{eq}}_i| \le K e^{-ct} \sum_j |f_j(0) - f^{\mathrm{eq}}_j|$ for every solution, $t \ge 0$ and $1 \le i \le N$, the equilibrium is Lyapunov stable, and every solution converges to it.
5. The equilibrium frequencies $p_i = f^{\mathrm{eq}}_i / F_{\mathrm{eq}}$ are positive and sum to $1$.

**Proposition (simple BDIM).** For the simple BDIM with $\theta = \lambda/\delta$:

1. $f^{\mathrm{eq}}_i = \frac{\nu}{\lambda}\,\frac{\theta^i}{i}$ and $p_i = \dfrac{\theta^i / i}{\sum_{j=1}^{N} \theta^j / j}$ for $1 \le i \le N$, a truncated logarithmic distribution;
2. in the balanced case $\theta = 1$, $p_i = \big(i \sum_{j=1}^N 1/j\big)^{-1}$, a power law of exponent $-1$;
3. if $N \ge 3$, then for every real $\gamma$, some $C$ gives $p_i = C\,i^{-\gamma}$ for all $1 \le i \le N$ if and only if $\lambda = \delta$ and $\gamma = 1$;
4. with $f^{\mathrm{eq}}_i$ given by the same formula for every $i \ge 1$, for every real $\gamma$, some $C > 0$ gives $f^{\mathrm{eq}}_i\, i^{\gamma} \to C$ as $i \to \infty$ if and only if $\lambda = \delta$ and $\gamma = 1$.

## Remarks

The source's claims beyond the statement above. The source works at large $N$, as it says after its Proposition 1: "The principal goal of the treatment that follows is the analysis of the asymptotic behavior of equilibrium frequencies and sizes of domain families … at large $N$." After its Proposition 2 it draws the consequence for an asymptotic power law: "If, additionally, the degree of the asymptotic is *not equal* to -1, then the system dynamics *cannot* be described by a *simple* BDIM."

## Sources

- G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and death of protein domains: a simple model of evolution explains power law behavior", BMC Evolutionary Biology 2 (2002) 18, Eqs. (2.1)–(2.3), (3.1)–(3.8), Propositions 1 and 2, <https://doi.org/10.1186/1471-2148-2-18>, PMCID PMC137606. Derived here: the positivity of the equilibrium and of the frequencies, the explicit rate and the uniform constant of the exponential bounds, and the exact power-law clause for $N \ge 3$.
