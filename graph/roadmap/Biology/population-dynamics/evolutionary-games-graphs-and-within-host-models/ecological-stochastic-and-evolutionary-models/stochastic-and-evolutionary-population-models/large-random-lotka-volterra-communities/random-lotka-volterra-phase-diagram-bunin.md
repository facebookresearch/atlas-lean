# Unique-equilibrium regime and multiple-equilibria transition of large random Lotka–Volterra systems

Open problem recorded by Akjouj et al.: for the Lotka–Volterra system with N species, unit growth rates and i.i.d. Gaussian interactions of variance 1/(α²N), determine the set of fixed α ≤ √2 for which a unique globally stable equilibrium holds with probability tending to one; physics predicts the transition at α = 1/√2.

For $N \ge 1$ species with abundances $x_i \ge 0$ consider

$$\frac{dx_i}{dt} = x_i\big(1 - x_i + (\Gamma x)_i\big), \qquad i = 1, \dots, N,$$

with the interaction matrix of the source's model (8)-(ii), $\Gamma_{ij} = A_{ij}/(\alpha\sqrt N)$, where $\alpha > 0$ is fixed and the $A_{ij}$ are independent standard Gaussian variables (the setting of the source's Table 1, which takes $r_i = 1$). An equilibrium $x^* \ge 0$ that no absent species can invade solves the linear complementarity problem $x^*_i \ge 0$, $1 - x^*_i + (\Gamma x^*)_i \le 0$, $x^*_i\,(1 - x^*_i + (\Gamma x^*)_i) = 0$ for all $i$.

By the source's Theorem 3.3, if $\alpha > \sqrt 2$ then almost surely, for all large $N$, this problem has a unique solution and every trajectory started in $(0, \infty)^N$ converges to it. The source's Table 1 marks the corresponding question for fixed $\alpha$ below $\sqrt 2$ (existence of a unique equilibrium, feasibility, abundance distribution and proportion of vanishing species) as an open question, and its Section 6.2 states that a mathematical understanding of the regimes with multiple equilibria or non-equilibrium attractors, and of the associated thresholds, is open. Physics analyses predict a transition from a phase with a unique globally attractive fixed point to a phase with multiple attractors. In the notation $\alpha_{ij} = \mu/N + \sigma z_{ij}/\sqrt N$ with correlation $\gamma$ between $z_{ij}$ and $z_{ji}$, Galla's generating-functional analysis finds the stable fixed-point solution valid for $\sigma < \sigma_c$ with $\sigma_c^2 = 2/(1 + \gamma)^2$ (his Eq. (15)), and Bunin's phase diagram, as reproduced in Figure 1 of Roy, Biroli, Bunin and Cammarota, places the transition at $\gamma = 0$ on the line $\sigma = \sqrt 2$, independently of $\mu$. The present model is the case $\mu = 0$, $\gamma = 0$, $\sigma = 1/\alpha$, so the predicted transition is at $\alpha = 1/\sqrt 2$, while the rigorous result covers $\alpha > \sqrt 2$.

## What would settle it

Theorems determining, for every fixed $\alpha \in (0, \sqrt 2]$, whether the probability that the system has a unique globally stable equilibrium tends to one as $N \to \infty$, thereby identifying the set of such $\alpha$ (which need not be an interval), and in particular confirming or refuting that it is exactly $(1/\sqrt 2, \sqrt 2]$ as the physics prediction suggests.

## Status

Status (as of 2026-12-12): Open problem as posed by Akjouj, Barbier, Clenet, Hachem, Maïda, Massol, Najim and Tran (2024, Section 3.5.4, Table 1, and Section 6.2). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The regime $\alpha > \sqrt 2$ is settled by the source's Theorem 3.3, building on Bizeul and Najim and on Clenet, El Ferchichi and Najim; Akjouj, Hachem, Maïda and Najim describe the statistics of the unique equilibrium where it is known to exist. Bunin derives a phase diagram with a transition from a unique globally attractive fixed point to multiple dynamical attractors, Galla obtains the threshold $\sigma_c = \sqrt 2/(1 + \gamma)$, Roy, Biroli, Bunin and Cammarota reproduce Bunin's phase diagram and study the multiple-attractor phase numerically, and Biroli, Bunin and Cammarota analyze the critical symmetric case, all at a physical level of rigor.

## Depends on

- [Unique equilibrium and feasibility in large random Lotka–Volterra communities](unique-equilibrium-and-feasibility-in-large-random-lotka-volterra-communities.md)

## Proof depends on

None.

## Expansion

A formal statement defines the random matrix $\Gamma$ of model (8)-(ii), the Lotka–Volterra flow on $[0, \infty)^N$, saturated equilibria as solutions of the linear complementarity problem, and the event `UniqueGloballyStable N` that the problem has exactly one solution attracting every interior trajectory. The open problem asks to determine the set `{α ∈ (0, √2] | Tendsto (fun N => P (UniqueGloballyStable α N)) atTop (𝓝 1)}`, for instance whether it equals `Set.Ioc (1/√2) √2`.

## Sources

- I. Akjouj, M. Barbier, M. Clenet, W. Hachem, M. Maïda, F. Massol, J. Najim and V. C. Tran, *Complex systems in ecology: a guided tour with large Lotka–Volterra models and random matrices*, Proceedings of the Royal Society A 480 (2024), 20230284, <https://doi.org/10.1098/rspa.2023.0284>; locators (model (8), Theorem 3.3, Section 3.5.4 with Table 1, Section 6.2) follow arXiv:2212.06136v1 <https://arxiv.org/abs/2212.06136v1>.
- G. Bunin, *Ecological communities with Lotka–Volterra dynamics*, Physical Review E 95 (2017), 042414. <https://doi.org/10.1103/physreve.95.042414>
- T. Galla, *Dynamically evolved community size and stability of random Lotka–Volterra ecosystems*, Europhysics Letters 123 (2018), 48004, <https://doi.org/10.1209/0295-5075/123/48004>; locator (Eq. (15)) follows arXiv:1808.06660v1 <https://arxiv.org/abs/1808.06660v1>.
- F. Roy, G. Biroli, G. Bunin and C. Cammarota, *Numerical implementation of dynamical mean field theory for disordered systems: application to the Lotka–Volterra model of ecosystems*, Journal of Physics A: Mathematical and Theoretical 52 (2019), 484001, <https://doi.org/10.1088/1751-8121/ab1f32>; locator (Figure 1, reproducing Bunin's phase diagram) follows arXiv:1901.10036v1 <https://arxiv.org/abs/1901.10036v1>.
- P. Bizeul and J. Najim, *Positive solutions for large random linear systems*, Proceedings of the American Mathematical Society 149 (2021), 2333–2348. <https://doi.org/10.1090/proc/15383>
- M. Clenet, H. El Ferchichi and J. Najim, *Equilibrium in a large Lotka–Volterra system with pairwise correlated interactions*, Stochastic Processes and their Applications 153 (2022), 423–444. <https://doi.org/10.1016/j.spa.2022.08.004>
- I. Akjouj, W. Hachem, M. Maïda and J. Najim, *Equilibria of large random Lotka–Volterra systems with vanishing species: a mathematical approach*, Journal of Mathematical Biology 89 (2024), 61. <https://doi.org/10.1007/s00285-024-02155-z>
- G. Biroli, G. Bunin and C. Cammarota, *Marginally stable equilibria in critical ecosystems*, New Journal of Physics 20 (2018), 083051. <https://doi.org/10.1088/1367-2630/aada58>
