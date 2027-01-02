# Fixation probability of a mutant under time-varying birth and death rates

**Model.** Asexual organisms of wild type $W$ and mutant type $M$ share a carrying capacity $K > 0$. As long as the total population size $N$ is at most $K$, an organism of type $i$ divides at rate $f_i(t)(1 - N/K)$, where $f_i(t) \ge 0$, continuous on $[0, \infty)$, is the time-dependent fitness; it dies at constant rate $g_i \ge 0$. The wild-type population is described deterministically: $N_W$, with $0 < N_W(0) \le K$, solves on $[0, \infty)$

$$\frac{dN_W}{dt} = \Bigl[f_W(t)\Bigl(1 - \frac{N_W}{K}\Bigr) - g_W\Bigr] N_W .$$

In a deteriorating environment the wild-type fitness decays, for instance as the Hill function $f_W(t) = 1/(1 + (t/\theta)^n)$ with $\theta>0$ and $n>0$. Mutants are few when they arise. While $N_M \ll N_W$, the mutant contribution to crowding is neglected, and for the survival calculation the lineage is modelled as a linear birth–death process with birth rate $f_M(t)(1 - N_W(t)/K)$ and death rate $g_M$.

**Proposition.**

1. Let a single mutant appear at time $t_0 \ge 0$, and let $P(t, i)$, the probability of $i$ mutants at time $t$, solve with values in $[0, 1]$ the master equation of this birth–death process started from one mutant at time $t_0$. Then the probability that the mutant lineage never dies out, $p_{\mathrm{fix}}(t_0) = 1 - \lim_{t \to \infty} P(t, 0)$, is

    $$p_{\mathrm{fix}}(t_0) = \frac{1}{1 + g_M \int_{t_0}^{\infty} e^{\rho(t)}\, dt}, \qquad \rho(t) = \int_{t_0}^{t} \Bigl[g_M - f_M(u)\Bigl(1 - \frac{N_W(u)}{K}\Bigr)\Bigr] du ,$$

    read as $0$ when $g_M > 0$ and the integral diverges, and as $1$ when $g_M = 0$.

2. If $f_W(t) \to 0$ as $t \to \infty$ and $g_W > 0$, then for a mutant of constant fitness $f_M = c$ with $0 < c$ and $g_M \le c$, $p_{\mathrm{fix}}(t_0) \to 1 - g_M/c$ as $t_0 \to \infty$.

## Proof outline

The generating function $\varphi(z, t) = \sum_i z^i P(t, i)$ of the number of mutants solves the first-order linear partial differential equation of a birth–death process with birth rate $f_M(t)(1 - N_W(t)/K)$ and death rate $g_M$. Its solution by characteristics gives the extinction probability $\lim_{t \to \infty} \varphi(0, t)$ of a linear birth–death process whose rates change with time, a formula due to Kendall (1948), and $p_{\mathrm{fix}}(t_0) = 1 - \lim_{t \to \infty} \varphi(0, t)$. With constant rates $f_M > g_M$ and no competition the formula reduces to $1 - g_M/f_M$, the survival probability of a supercritical linear birth–death process: [Kendall's extinction probability](../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md) at constant rates tends to $g_M/f_M$.

## Remarks

Item 2 needs $g_M \le c$. If $c < g_M$, the birth rate of the mutant is at most $c$, so $\rho(t) \ge (g_M - c)(t - t_0)$, the integral diverges and $p_{\mathrm{fix}}(t_0) = 0$ for every $t_0$. For example, $f_W = 0$, $g_W = 1$, $K = 1$, $N_W(t) = e^{-t}/2$, $f_M = 1$ and $g_M = 2$ give $p_{\mathrm{fix}}(t_0) = 0$, not $1 - g_M/f_M = -1$.

The source's claims beyond the statement above. For large $t_0$, while the wild type is not yet extinct, the source has the fixation probability of its Eq. (4) converge to $1 - g_G/f_G$ for generalist mutants ($G$), whose fitness $f_G$ is constant, and to $1 - g_S$ for specialist mutants ($S$), whose fitness increases to $1$ with the change of the environment; its simulations agree (Results, "Fixation probability of mutants: on the importance of good timing", Figs. 2A and S4A). The authors interpret these limits by the diminishing competition from the wild type: a mutant that arises shortly before the wild type dies out meets hardly any, so that early random extinction accounts for the remaining failures (same place). In the source's figures, mutants that arise later in the deterioration are much more likely to fix, because their selective advantage grows and the competition with the declining wild type weakens (same place, Fig. 2). Separately, an approximation that sets the wild-type population to zero after $\tilde\theta$ gives, for constant $f_G>0$ with $0\le g_G\le f_G$, $p^G_{\mathrm{fix}}(t_0) = 1 - g_G/f_G$ for a generalist when $t_0>\tilde\theta$, the survival probability at constant rates and without competition (Supporting Information, Section 7.1.1, Eq. (S18)).

## Sources

- L. Marrec and A.-F. Bitbol, "Adapt or Perish: Evolutionary Rescue in a Gradually Deteriorating Environment", *Genetics* (2020), <https://doi.org/10.1534/genetics.120.303624> (PMC7536851; Equations (1), (3), (4) and (5); Results, "Fixation probability of mutants: on the importance of good timing", the paragraph on large $t_0$; Models and Methods, the generalist mutants' fitness $f_G = 0.5$, with $g_G = 0.1$ in the figure captions; Supporting Information, Section 2.2 and Fig. S4A, and Section 7.1.1, Eq. (S18), for generalist mutants with $f_G > g_G$). Open copy of the Supporting Information: arXiv:2005.01625v2, <https://arxiv.org/abs/2005.01625v2>.
- D. G. Kendall, *On the generalized "birth-and-death" process*, Annals of Mathematical Statistics 19 (1948), 1–15 (cited, not read).
