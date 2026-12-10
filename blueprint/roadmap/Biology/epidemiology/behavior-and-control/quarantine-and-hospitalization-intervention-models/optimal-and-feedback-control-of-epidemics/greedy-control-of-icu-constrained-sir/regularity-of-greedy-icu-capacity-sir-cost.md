# Regularity of greedy ICU-capacity SIR cost

This page concerns the smoothness of the total cost of the greedy contact-reduction policy for an SIR epidemic model with an ICU capacity constraint, seen as a function of the initial susceptible and infected proportions on the set of states that can be kept below capacity.

**Model.** Susceptible and infected proportions $s(t)$ and $i(t)$ evolve under a contact-reduction control $a(t) \in [0, \bar a]$, $\bar a \in (0,1)$:

$$
\dot s = -\beta(1-a)\,s\,i, \qquad \dot i = \big(\beta(1-a)s - \gamma\big)\,i,
$$

with contact rate $\beta > 0$, recovery rate $\gamma$ satisfying $0 < \gamma < \beta(1-\bar a)$, and initial state $(s_0, i_0)$ in the triangle $\{s, i \ge 0,\ s + i \le 1\}$. An ICU capacity $i^*$ imposes the state constraint $i(t) \le i^*$. The **green zone** $\mathcal{G} = \{s_0 \le \phi(i_0)\}$ is the set of states that respect the constraint with no intervention, and the **yellow zone** $\mathcal{Y} = \{s_0 \le \psi(i_0)\}$ the set that can be kept below $i^*$ by some admissible control; here $\log$ is the natural logarithm, $x = \phi(i) \ge \gamma/\beta$ solves $-x + \frac{\gamma}{\beta}\log x = i - i^* + \frac{\gamma}{\beta}\log\frac{\gamma}{\beta} - \frac{\gamma}{\beta}$, and $\psi$ is defined the same way with $\gamma/\beta$ replaced by $\gamma/(\beta(1-\bar a))$.

**Control problem.** For $(s_0, i_0) \in \mathcal{Y}$ minimize, over controls keeping $i \le i^*$,

$$
J(s_0, i_0, a) = \int_0^{\infty} l_1\big(s(t), i(t), a(t)\big)\,\mathbf{1}_{s(t) \ge \phi(i(t))}\,dt,
$$

where $\mathbf{1}_{s(t) \ge \phi(i(t))}$ equals $1$ when $s(t) \ge \phi(i(t))$ and $0$ otherwise, and the running cost $l_1 \ge 0$ is lower semicontinuous, nondecreasing in $a$, has convex value sets $\{l_1(s,i,a) : a \in [0,\bar a]\}$, and satisfies $l_1(s, i, 0) = 0$ on $\mathcal{Y}$. The **greedy feedback** acts only on the active boundary $\partial\mathcal{Y}^+ = \big([\frac{\gamma}{\beta}, \frac{\gamma}{\beta(1-\bar a)}] \times \{i^*\}\big) \cup \{(\psi(i), i) : 0 < i \le i^*\}$:

$$
a^*(s, i) = \Big[\Big(1 - \frac{\gamma}{\beta s}\Big)^{+} \wedge \bar a\Big]\,\mathbf{1}_{\partial\mathcal{Y}^+}(s, i),
$$

where $x^+ = \max\{x, 0\}$, $x \wedge y = \min\{x, y\}$, and $\mathbf{1}_{\partial\mathcal{Y}^+}(s, i)$ equals $1$ on $\partial\mathcal{Y}^+$ and $0$ elsewhere. The greedy policy uses the control $a(t) = a^*(s(t), i(t))$. It does nothing until the state is about to leave $\mathcal{Y}$, then applies $\bar a$ along $s = \psi(i)$ and, once $i = i^*$, the minimal control $1 - \gamma/(\beta s)$ that holds $i$ at capacity.

**Theorem.** Let $W = J(\cdot, \cdot, a^*)$ be the cost of the greedy policy. If $l_1$ is continuous, $W$ is continuous and differentiable almost everywhere on $\mathcal{Y}$.

## Sources

- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, "SIR Epidemics with State-Dependent Costs and ICU Constraints: A Hamilton–Jacobi Verification Argument and Dual LP Algorithms", Applied Mathematics & Optimization 86 (2022), 23, <https://doi.org/10.1007/s00245-022-09884-x>. Published version of arXiv:2110.11625, cited next; locators there refer to the arXiv version.
- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, *SIR Epidemics With State-Dependent Costs and ICU Constraints: A Hamilton-Jacobi Verification Argument and Dual LP Algorithms*, arXiv 2021. Section 3, Theorem 2 (item 3). <https://doi.org/10.48550/arXiv.2110.11625>
