# Feller diffusion coalescent tree as an inhomogeneous pure-birth process

**Setting.** Let $\alpha \in \mathbb R$, $x_0 > 0$ and $t > 0$. A [Feller genealogy](is-feller-genealogy.md) with drift $\alpha$, initial mass $x_0$ and observation time $t$ is a random genealogy derived from the spatial branching flow of the Feller diffusion with generator $\tfrac12 x\,\partial_x^2 + \alpha x\,\partial_x$ started from $X(0) = x_0$: at each time $u \in [0, t)$ its lineages are the ancestors, at time $u$, of the population at time $t$, counted by the number $n(u)$ of lineages (the càdlàg version of the count), with the parent map that sends each lineage at a later time to its ancestor at time $u$. For $0 < s$ let

$$\hat\lambda(s) = \frac{\alpha}{1 - e^{-\alpha s}}, \qquad \hat\mu(s) = \hat\lambda(s)\, e^{-\alpha s} \qquad (\alpha \ne 0),$$

and $\hat\lambda(s) = \hat\mu(s) = 1/s$ for $\alpha = 0$, and let the [coalescent birth rate](coalescent-birth-rate.md) be $\lambda^{\mathrm{coal}}(u; t) = \hat\lambda(t - u)$ for $0 \le u < t$, that is, $\alpha / (1 - e^{-\alpha(t-u)})$ for $\alpha \ne 0$ and $1/(t - u)$ for $\alpha = 0$.

A genealogy follows the [pure-birth law](is-pure-birth-law.md) with continuous nonnegative per-lineage rate $r$ on a time interval $I$ when the lineage counts are measurable, almost surely nondecreasing and right-continuous on $I$ with jumps of size one, every lineage at a later time descends from a lineage at an earlier time through a nondecreasing parent map, and for all $u \le v$ in $I$, conditionally on the whole unmarked tree up to time $u$ and on $n(u) = n$, the numbers of descendants at time $v$ of the $n$ lineages at time $u$ are independent, each taking the value $m \ge 1$ with probability $p (1 - p)^{m-1}$, where $p = \exp\big(-\int_u^v r(w)\, dw\big)$.

**Theorem.** A Feller genealogy with drift $\alpha$, initial mass $x_0$ and observation time $t$ exists, and every such genealogy satisfies the [coalescent-tree law](feller-coalescent-tree-law.md):

1. on $[0, t)$ it follows the pure-birth law with per-lineage rate $\lambda^{\mathrm{coal}}(\cdot\,; t)$, and $\lambda^{\mathrm{coal}}(u; t) \to \infty$ as $u \uparrow t$;
2. the population mass at time $t$ is positive with positive probability, and conditionally on that event $n(u) \to \infty$ almost surely as $u \uparrow t$;
3. for every $0 < s < t$, with $b = \hat\lambda(s)$ and $d = \hat\mu(s)$: $b > 0$, $d > 0$, $b - d = \alpha$ and $d/b = e^{-\alpha s}$; for $\alpha \ne 0$ these two relations determine $b$ and $d$; $\hat\lambda(s)$ and $\hat\mu(s)$, as functions of the drift, tend to $1/s$ as the drift tends to $0$; for $0 \le u \le t - s$, $\lambda^{\mathrm{coal}}(u; t) = b\,\big(1 - p_0(t - s - u)\big)$, where $p_0$ is the [extinction probability](../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md) of the linear birth–death process with birth rate $b$ and death rate $d$; and on $[0, t - s]$ the genealogy follows the pure-birth law with this rate, the rate of the reconstructed linear birth–death process with rates $b$ and $d$ observed at time $t - s$.

## Sources

- Conrad J. Burden and Robert C. Griffiths, "Coalescence and sampling distributions for Feller diffusions", *Theoretical Population Biology* 155 (2024), 67–76, <https://doi.org/10.1016/j.tpb.2023.12.001>. Numbering as in the preprint arXiv:2210.12894v2, <https://arxiv.org/abs/2210.12894v2>: abstract and Section 2.3 (initial condition $X(0) = x_0$), and Section 5, Lemma 2 and Theorem 3 (population coalescence at fixed $t$ as $s \to 0$).
