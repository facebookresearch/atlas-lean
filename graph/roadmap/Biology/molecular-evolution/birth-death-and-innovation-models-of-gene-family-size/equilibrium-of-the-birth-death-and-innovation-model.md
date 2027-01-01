# Equilibrium of the birth, death and innovation model

Fix a maximal family size $N \ge 2$. Let $f_i(t) \ge 0$ be the number of gene (or protein-domain) families with exactly $i$ members, $1 \le i \le N$. A family of size $i$ gains a member (duplication, "birth") at rate $\lambda_i > 0$ for $1 \le i \le N-1$ and loses one ("death") at rate $\delta_i > 0$ for $1 \le i \le N$; a family of size $1$ that loses its member disappears, and new singleton families arise ("innovation") at a constant rate $\nu > 0$. The **master birth, death and innovation model (BDIM)** is the linear system

$$\begin{aligned}
\dot f_1 &= -(\lambda_1 + \delta_1) f_1 + \delta_2 f_2 + \nu,\\
\dot f_i &= \lambda_{i-1} f_{i-1} - (\lambda_i + \delta_i) f_i + \delta_{i+1} f_{i+1}, \qquad 1 < i < N,\\
\dot f_N &= \lambda_{N-1} f_{N-1} - \delta_N f_N,
\end{aligned}$$

and the total number of families $F = \sum_i f_i$ obeys $\dot F = \nu - \delta_1 f_1$. The **simple BDIM** is the special case $\lambda_i = \lambda i$, $\delta_i = \delta i$ (each member duplicates and is lost independently at per-member rates $\lambda, \delta$).

**Proposition (unique equilibrium).** The master BDIM has a unique equilibrium,

$$f_1 = \frac{\nu}{\delta_1}, \qquad f_i = \frac{\nu}{\delta_i} \prod_{j=1}^{i-1} \frac{\lambda_j}{\delta_j} \quad (2 \le i \le N), \qquad F_{\mathrm{eq}} = \nu \sum_{i=1}^{N} \frac{1}{\delta_i} \prod_{j=1}^{i-1} \frac{\lambda_j}{\delta_j},$$

and it is globally asymptotically stable: every solution converges to it exponentially fast. The equilibrium frequencies are $p_i = f_i / F_{\mathrm{eq}}$.

**Proposition (simple BDIM).** For the simple BDIM with $\theta = \lambda/\delta$,

$$f_i = \frac{\nu}{\lambda}\,\frac{\theta^i}{i}, \qquad p_i = \frac{\theta^i / i}{\sum_{j=1}^{N} \theta^j / j},$$

so the equilibrium frequencies follow the truncated logarithmic distribution; in the balanced case $\theta = 1$ they are $p_i = \big(i \sum_{j=1}^N 1/j\big)^{-1}$, a power law of exponent $-1$. Consequently, when $N \ge 3$, no simple BDIM has equilibrium frequencies that follow a power law $p_i = c\,i^{\alpha}$ for all $1 \le i \le N$ with an exponent $\alpha \ne -1$.

## Remarks

The source's claims beyond the statement above. The source works at large $N$: after its Proposition 1 it says that what follows aims chiefly at how domain-family sizes and their equilibrium frequencies behave asymptotically at large $N$. After its Proposition 2 it draws the consequence for an asymptotic power law: if in addition the asymptotic's degree differs from -1, no simple BDIM can describe the system's dynamics.

## Sources

- G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and death of protein domains: a simple model of evolution explains power law behavior", BMC Evolutionary Biology 2 (2002) 18, Eqs. (2.1)–(2.3), (3.1)–(3.8), Propositions 1 and 2, <https://doi.org/10.1186/1471-2148-2-18>, PMCID PMC137606.
