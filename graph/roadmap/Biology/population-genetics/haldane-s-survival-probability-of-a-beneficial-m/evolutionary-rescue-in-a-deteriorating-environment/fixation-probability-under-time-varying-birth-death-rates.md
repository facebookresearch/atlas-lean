# Fixation probability of a mutant under time-varying birth and death rates

**Model.** Asexual organisms of wild type $W$ and mutant type $M$ share a carrying capacity $K > 0$. An organism of type $i$ divides at rate $f_i(t)(1 - N/K)$, where $N$ is the total population size and $f_i(t) \ge 0$, continuous on $[0, \infty)$, is the time-dependent fitness, and dies at constant rate $g_i \ge 0$. The wild-type population is described deterministically: $N_W$, with $0 < N_W(0) \le K$, solves on $[0, \infty)$

$$\frac{dN_W}{dt} = \Bigl[f_W(t)\Bigl(1 - \frac{N_W}{K}\Bigr) - g_W\Bigr] N_W .$$

In a deteriorating environment the wild-type fitness decays, for instance as the Hill function $f_W(t) = 1/(1 + (t/\theta)^n)$. Mutants are few when they arise, so while $N_M \ll N_W$ a mutant lineage is a linear birth–death process with birth rate $f_M(t)(1 - N_W(t)/K)$ and death rate $g_M$.

**Proposition.**

1. Let a single mutant appear at time $t_0 \ge 0$, and let $P(t, i)$, the probability of $i$ mutants at time $t$, solve with values in $[0, 1]$ the master equation of this birth–death process started from one mutant at time $t_0$. Then the probability that the mutant lineage never dies out, $p_{\mathrm{fix}}(t_0) = 1 - \lim_{t \to \infty} P(t, 0)$, is

    $$p_{\mathrm{fix}}(t_0) = \frac{1}{1 + g_M \int_{t_0}^{\infty} e^{\rho(t)}\, dt}, \qquad \rho(t) = \int_{t_0}^{t} \Bigl[g_M - f_M(u)\Bigl(1 - \frac{N_W(u)}{K}\Bigr)\Bigr] du ,$$

    read as $0$ when $g_M > 0$ and the integral diverges.

2. If $f_W(t) \to 0$ as $t \to \infty$ while $g_W > 0$, then $N_W(t) > 0$ for all $t$ and $N_W(t) \to 0$, and for a mutant of constant fitness $f_M = c$ with $0 < c$ and $g_M \le c$, $p_{\mathrm{fix}}(t_0) \to 1 - g_M/c$ as $t_0 \to \infty$.

## Remarks

The source's claims beyond the statement above. For its generalist ($G$, constant fitness) and specialist ($S$) mutants: "For large $t_0$, if the W population is not extinct yet, the fixation probability $p_{\mathrm{fix}}$ in Eq. 4 converges to $1 - g_G/f_G$ (resp. $1 - g_S$) for G (resp. S) mutants, which is corroborated by our simulation results (see Figs. 2A and S4A). This simple limit can be interpreted as follows: mutants appearing just before the extinction of the W population face negligible competition, and thus they survive and fix unless they undergo rapid stochastic extinction" (Results, "Fixation probability of mutants: on the importance of good timing"). Within its approximation in which the wild type dies out at a time $\tilde\theta$, Eq. (S18) gives $p^G_{\mathrm{fix}}(t_0) = 1 - g_G/f_G$ for $t_0 > \tilde\theta$, "which corresponds to the probability that the mutant lineage survives rapid stochastic extinction in a constant-rate birth-death process, in the absence of competition" (Supporting Information, Section 7.1.1).

## Sources

- L. Marrec and A.-F. Bitbol, "Adapt or Perish: Evolutionary Rescue in a Gradually Deteriorating Environment", *Genetics* (2020), <https://doi.org/10.1534/genetics.120.303624> (PMC7536851; Equations (1), (3), (4) and (5); Results, "Fixation probability of mutants: on the importance of good timing", the paragraph on large $t_0$; Models and Methods, the generalist mutants' fitness $f_G = 0.5$, with $g_G = 0.1$ in the figure captions; Supporting Information, Section 2.2 and Fig. S4A, and Section 7.1.1, Eq. (S18), for generalist mutants with $f_G > g_G$). Open copy of the Supporting Information: arXiv:2005.01625v2, <https://arxiv.org/abs/2005.01625v2>.
