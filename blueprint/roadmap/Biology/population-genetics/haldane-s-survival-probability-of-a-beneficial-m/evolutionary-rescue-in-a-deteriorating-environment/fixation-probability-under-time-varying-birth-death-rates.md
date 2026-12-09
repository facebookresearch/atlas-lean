# Fixation probability of a mutant under time-varying birth and death rates

**Model.** Asexual organisms of wild type $W$ and mutant type $M$ share a carrying capacity $K$. An organism of type $i$ divides at rate $f_i(t)(1 - N/K)$, where $N$ is the total population size and $f_i(t)$ the time-dependent fitness, and dies at constant rate $g_i$. In a deteriorating environment the wild-type fitness decays, for instance as the Hill function

$$f_W(t) = \frac{1}{1 + (t/\theta)^n},$$

and the wild-type population is described deterministically by

$$\frac{dN_W}{dt} = \Bigl[f_W(t)\Bigl(1 - \frac{N_W}{K}\Bigr) - g_W\Bigr] N_W .$$

Mutants are few when they arise, so while $N_M \ll N_W$ a mutant lineage is a linear birth–death process with birth rate $f_M(t)(1 - N_W(t)/K)$ and death rate $g_M$.

**Proposition.** The probability that a single mutant appearing at time $t_0$ founds a lineage that does not go extinct is

$$p_{\mathrm{fix}}(t_0) = \frac{1}{1 + g_M \int_{t_0}^{\infty} e^{\rho(t)}\, dt}, \qquad \rho(t) = \int_{t_0}^{t} \Bigl[g_M - f_M(u)\Bigl(1 - \frac{N_W(u)}{K}\Bigr)\Bigr] du .$$

If $f_W(t) \to 0$ as $t \to \infty$ while $g_W > 0$, so that $N_W(t) \to 0$, then for a mutant of constant fitness $f_M > g_M$, $p_{\mathrm{fix}}(t_0) \to 1 - g_M/f_M$ as $t_0 \to \infty$.

## Remarks

The source states this limit for its generalist mutants, of constant fitness $f_G$ and death rate $g_G$, assuming $f_G > g_G$ (Supporting Information, Section 2.2 and Fig. S4A; Section 7.1.1, Eq. (S18)), as the limit of $p_{\mathrm{fix}}$ for large $t_0$ while the wild type is not yet extinct, and reads it as the survival of a mutant lineage that escapes early stochastic extinction. It says nothing for $f_M \le g_M$; see the Expansion.

## Expansion

Let $\varphi(z,t) = \sum_i z^i P(i, t \mid 1, t_0)$ be the generating function of the mutant count. It solves the first-order linear PDE of a birth–death process with rates $\lambda(t)$ and $\mu$, whose solution by characteristics gives the classical extinction probability $\lim_{t\to\infty}\varphi(0,t)$ of a time-inhomogeneous linear birth–death process; $p_{\mathrm{fix}} = 1 - \lim_{t \to \infty} \varphi(0,t)$. Mutants arising later have larger $p_{\mathrm{fix}}$, both because their selective advantage grows and because competition with the decaying wild type weakens. With constant rates and no competition the formula reduces to $1 - g_M/f_M$, the survival probability of a supercritical linear birth–death process.

Derived here, not stated in the source: for $f_M < g_M$ the limit fails: the mutant birth rate is at most $f_M$, so $\rho(t) \ge (g_M - f_M)(t - t_0)$, the integral diverges and $p_{\mathrm{fix}}(t_0) = 0$ for every $t_0$. For example, $f_W = 0$, $g_W = 1$, $K = 1$, $N_W(t) = e^{-t}/2$, $f_M = 1$ and $g_M = 2$ give $p_{\mathrm{fix}}(t_0) = 0$, not $1 - g_M/f_M = -1$.

## Sources

- L. Marrec and A.-F. Bitbol, "Adapt or Perish: Evolutionary Rescue in a Gradually Deteriorating Environment", *Genetics* (2020), <https://doi.org/10.1534/genetics.120.303624> (PMC7536851; Equations (1), (3), (4) and (5); Results, "Fixation probability of mutants: on the importance of good timing", the paragraph on large $t_0$; Models and Methods, the generalist mutants' fitness $f_G = 0.5$, with $g_G = 0.1$ in the figure captions; Supporting Information, Section 2.2 and Fig. S4A, and Section 7.1.1, Eq. (S18), for generalist mutants with $f_G > g_G$). Open copy of the Supporting Information: arXiv:2005.01625v2, <https://arxiv.org/abs/2005.01625v2>.
