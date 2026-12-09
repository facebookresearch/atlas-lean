# Entry–exit delay in the Poletti imitation-dynamics model

**Model.** Let $S, I$ be the susceptible and infective fractions and $x \in [0,1]$ the fraction of susceptibles using normal behavior. Normal behavior has transmission rate $\beta_n$ with $\beta_n/\gamma > 1$; altered behavior (distancing, masks) has $0 < \beta_a < \beta_n$ and $\beta_a/\gamma < 1$. Payoffs are $p_n = -m_n I$ and $p_a = -k - m_a I$ with $m_n > m_a > 0$ and $k > 0$, and the threshold $I_c := k/(m_n - m_a)$ is assumed $< 1$. With imitation dynamics on a fast time scale $\rho = 1/\epsilon$:

$$\dot S = -(\beta_n x + \beta_a(1-x)) S I, \quad \dot I = (\beta_n x + \beta_a(1-x)) S I - \gamma I,$$

$$\epsilon \dot x = \epsilon\, x(1-x)(\beta_a - \beta_n) I + x(1-x)\big(k - (m_n - m_a) I\big).$$

**Slow arcs and the entry–exit integral.** A slow arc on the plane $x = 0$ (resp. $x = 1$) is a solution $(S(t), I(t))$, $t \ge 0$, of the system above at $\epsilon = 0$ with $x$ held at $0$ (resp. $1$), that is, of the SIR system $\dot S = -\beta S I$, $\dot I = \beta S I - \gamma I$ with $\beta = \beta_a$ (resp. $\beta = \beta_n$). Its entry–exit integral up to time $t_1$ is

$$\mathcal{I}(t_1) = \int_0^{t_1} \big(k - (m_n - m_a) I(t)\big)\,dt.$$

**Theorem.** Let $S_0 > 0$, $I_0 > 0$, $S_0 + I_0 \le 1$, $I_0 \ne I_c$ and $0 < x_0 < 1$. Let slow arcs $(S_j, I_j)$, $j = 0, \dots, n$, and times $\tau_j$, $j < n$, form a singular orbit from $(S_0, I_0, x_0)$ that terminates after finitely many steps:

- arc $j$ lies on the plane $x = 1$ if $j$ is even and $I_0 < I_c$ or $j$ is odd and $I_0 > I_c$, and on the plane $x = 0$ otherwise;
- arc $0$ starts at $(S_0, I_0)$, and for $j < n$ arc $j + 1$ starts at $(S_j(\tau_j), I_j(\tau_j))$;
- for $j < n$, $\tau_j$ is the first time $t_1 > 0$ at which the entry–exit integral of arc $j$ vanishes, and $I_j(\tau_j) \ne I_c$;
- arc $n$ lies on the plane $x = 1$, its entry–exit integral vanishes at no $t_1 > 0$, and $S_n(t) \to S_f$ as $t \to \infty$.

As a set, the singular orbit is the union of the segment from $(S_0, I_0, x_0)$ to $(S_0, I_0)$ on the plane of arc $0$, the arcs $j < n$ on their planes for $0 \le t \le \tau_j$, the segments $\{(S_j(\tau_j), I_j(\tau_j))\} \times [0, 1]$ for $j < n$, and arc $n$ on the plane $x = 1$ for all $t \ge 0$. Then:

1. for every $\epsilon > 0$ the system above has a solution from $(S_0, I_0, x_0)$ for $t \ge 0$;
2. for any choice of such solutions, one for each $\epsilon > 0$, the Hausdorff distance between the orbit $\{(S(t), I(t), x(t)) : t \ge 0\}$ and the singular orbit tends to $0$ as $\epsilon \to 0^+$;
3. for any such choice, for all small $\epsilon > 0$ the solution tends, as $t \to \infty$, to a point $(S_f^\epsilon, 0, 1)$, with $S_f^\epsilon \to S_f$ as $\epsilon \to 0^+$.

## Remarks

The source's claims beyond the statement above.

Schecter, Section 4.2: "One can check that equilibria with $x = 0$ are normally repelling for $I < \frac{k}{m_n-m_a}$ and normally attracting for $I > \frac{k}{m_n-m_a}$. Equilibria with $x = 1$ are the reverse."

Schecter, Section 4.4, Proposition 1: "For each point $(S_0, I_0)$ in $\hat{T}$ with $I_0 > \frac{k}{m_n-m_a}$, there is exactly one $t_1 > 0$ such that $(S_1, I_1) = (S(t_1), I(t_1))$ satisfies $\mathcal{I}_0((S_0, I_0), (S_1, I_1)) = 0$."

Schecter, Section 4.4, after Proposition 1: "Of course, $(S_1, I_1)$ lies in the region $I < \frac{k}{m_n-m_a}$."

Schecter, Section 4.6, step 2c of the construction of singular orbits: "Suppose there is no $t_1 > 0$ such that $\mathcal{I}_1((S_0, I_0), (S_1, I_1)) = 0$. Then the next orbit of $\mathcal{S}$ is $\{(S(t), I(t)) : t \ge 0\}$, a slow orbit. … The construction of $\mathcal{S}$ terminates."

Schecter, Section 4.6, after Theorem 1: "As was mentioned in the introduction, behavior changes because of encounters with other people whose behavior offers a higher payoff than one’s own, so the current behavior is “sticky.” The delay until behavior changes can be calculated in the limit from the entry–exit function."

## Sources

- S. Schecter, "Geometric singular perturbation theory analysis of an epidemic model with spontaneous human behavioral change", Journal of Mathematical Biology 82 (2021), article 54, Section 2 (the SIR model), Section 3 (the model (7)–(9)), model (7)–(12), Sections 4.2–4.6 (fast and slow limit systems, entry–exit integral (27), Proposition 1, singular orbits and Theorem 1), <https://doi.org/10.1007/s00285-021-01605-2>, PMCID PMC8092374.
- S. Schecter, "Geometric singular perturbation theory analysis of an epidemic model with spontaneous human behavioral change", arXiv:2006.09237v2 (2020), Sections 4.2–4.6, <https://arxiv.org/abs/2006.09237v2>.
