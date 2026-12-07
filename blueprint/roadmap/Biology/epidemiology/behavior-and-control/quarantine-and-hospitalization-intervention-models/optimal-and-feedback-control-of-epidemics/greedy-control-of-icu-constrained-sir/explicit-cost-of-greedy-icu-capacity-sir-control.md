# Explicit cost of greedy ICU-capacity SIR control

This page computes in closed form the total cost of the greedy contact-reduction policy for an SIR epidemic model whose infected proportion must stay below an ICU capacity, as a function of the initial susceptible and infected proportions.

**Model.** Susceptible and infected proportions $s(t)$ and $i(t)$ evolve under a contact-reduction control $a(t) \in [0, \bar a]$, $\bar a \in (0,1)$:

$$
\dot s = -\beta(1-a)\,s\,i, \qquad \dot i = \big(\beta(1-a)s - \gamma\big)\,i,
$$

with contact rate $\beta > 0$, recovery rate $\gamma$ satisfying $0 < \gamma < \beta(1-\bar a)$, and initial state $(s_0, i_0)$ in the triangle $\{s, i \ge 0,\ s + i \le 1\}$. An ICU capacity $i^*$ imposes the state constraint $i(t) \le i^*$, and the set of states with $i = i^*$ is the capacity line. The **green zone** $\mathcal{G} = \{s_0 \le \phi(i_0)\}$ is the set of states that respect the constraint with no intervention, and the **yellow zone** $\mathcal{Y} = \{s_0 \le \psi(i_0)\}$ the set that can be kept below $i^*$ by some admissible control; here $\log$ is the natural logarithm, $x = \phi(i) \ge \gamma/\beta$ solves $-x + \frac{\gamma}{\beta}\log x = i - i^* + \frac{\gamma}{\beta}\log\frac{\gamma}{\beta} - \frac{\gamma}{\beta}$, and $\psi$ is defined the same way with $\gamma/\beta$ replaced by $\gamma/(\beta(1-\bar a))$. The uncontrolled trajectory of a state is its trajectory under the control $a \equiv 0$.

**Control problem.** For $(s_0, i_0) \in \mathcal{Y}$ minimize, over controls keeping $i \le i^*$,

$$
J(s_0, i_0, a) = \int_0^{\infty} l_1\big(s(t), i(t), a(t)\big)\,\mathbf{1}_{s(t) \ge \phi(i(t))}\,dt,
$$

where $\mathbf{1}_{s(t) \ge \phi(i(t))}$ equals $1$ when $s(t) \ge \phi(i(t))$ and $0$ otherwise, and the running cost $l_1 \ge 0$ is lower semicontinuous, nondecreasing in $a$, has convex value sets $\{l_1(s,i,a) : a \in [0,\bar a]\}$, and satisfies $l_1(s, i, 0) = 0$ on $\mathcal{Y}$. The **greedy feedback** acts only on the active boundary $\partial\mathcal{Y}^+ = \big([\frac{\gamma}{\beta}, \frac{\gamma}{\beta(1-\bar a)}] \times \{i^*\}\big) \cup \{(\psi(i), i) : 0 < i \le i^*\}$:

$$
a^*(s, i) = \Big[\Big(1 - \frac{\gamma}{\beta s}\Big)^{+} \wedge \bar a\Big]\,\mathbf{1}_{\partial\mathcal{Y}^+}(s, i),
$$

where $x^+ = \max\{x, 0\}$, $x \wedge y = \min\{x, y\}$, and $\mathbf{1}_{\partial\mathcal{Y}^+}(s, i)$ equals $1$ on $\partial\mathcal{Y}^+$ and $0$ elsewhere. The greedy policy uses the control $a(t) = a^*(s(t), i(t))$. It does nothing until the state is about to leave $\mathcal{Y}$, then applies $\bar a$ along $s = \psi(i)$ and, once $i = i^*$, the minimal control $1 - \gamma/(\beta s)$ that holds $i$ at capacity.

**Lemma.** The cost $W = J(\cdot, \cdot, a^*)$ of the greedy policy is explicit: $W = 0$ on $\mathcal{G}$; for states whose uncontrolled trajectory first hits the capacity line at $(s_1, i^*)$,

$$
W(s_0, i_0) = \frac{1}{\gamma i^*}\int_{\gamma/\beta}^{s_1} l_1\Big(u, i^*, 1 - \frac{\gamma}{\beta u}\Big)\,du, \qquad s_1 - s_0 - i_0 + i^* - \frac{\gamma}{\beta}\log\frac{s_1}{s_0} = 0,
$$

and for states $(s_0, i_0) \in \mathcal{Y}$ whose uncontrolled trajectory first reaches the boundary $s = \psi(i)$ (at $s = s_2$), the cost of riding that boundary with $\bar a$ down to the entry point $(c, i^*)$ of the capacity line is added:

$$
W(s_0, i_0) = \frac{1}{\beta(1-\bar a)}\int_{c}^{s_2} \frac{l_1\big(s,\ \theta^* - s + c\log s,\ \bar a\big)}{s\,\big(\theta^* - s + c\log s\big)}\,ds + W(c, i^*), \qquad c = \frac{\gamma}{\beta(1-\bar a)}, \quad \theta^* = i^* + c - c\log c,
$$

where $\log s_2 = \frac{\beta(1-\bar a)}{\gamma\bar a}\big(s_0 + i_0 - \frac{\gamma}{\beta}\log s_0 - \theta^*\big)$, $\theta^* - s + c\log s = \psi^{-1}(s)$ is the value of $i$ on that boundary, and $W(c, i^*) = \frac{1}{\gamma i^*}\int_{\gamma/\beta}^{c} l_1\big(u, i^*, 1 - \frac{\gamma}{\beta u}\big)\,du$ is the previous formula with $s_1 = c$.

## Expansion

Along the uncontrolled flow $s + i - \frac{\gamma}{\beta}\log s$ is conserved, which locates the entry point $s_1$ on the capacity line; there the greedy control keeps $i \equiv i^*$, so $s$ decreases linearly at rate $\gamma i^*$ until $s = \gamma/\beta$, where the epidemic turns over and the state is green. Changing variables from time to $s$ gives the integral.

## Sources

- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, "SIR Epidemics with State-Dependent Costs and ICU Constraints: A Hamilton–Jacobi Verification Argument and Dual LP Algorithms", Applied Mathematics & Optimization 86 (2022), 23, <https://doi.org/10.1007/s00245-022-09884-x>. Published version of arXiv:2110.11625, cited next; locators there refer to the arXiv version.
- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, *SIR Epidemics With State-Dependent Costs and ICU Constraints: A Hamilton-Jacobi Verification Argument and Dual LP Algorithms*, arXiv 2021. Section 3, Lemma 1. <https://doi.org/10.48550/arXiv.2110.11625>
