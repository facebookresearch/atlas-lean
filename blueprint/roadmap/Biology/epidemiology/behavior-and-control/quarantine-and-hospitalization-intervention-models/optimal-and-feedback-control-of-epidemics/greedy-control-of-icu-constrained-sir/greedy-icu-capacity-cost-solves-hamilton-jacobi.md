# Greedy ICU-capacity cost solves Hamilton–Jacobi

This page asks whether the total cost of the greedy contact-reduction policy for an ICU-constrained SIR epidemic model solves the Hamilton–Jacobi equation of the state-constrained control problem, and under which condition on the running cost.

**Model.** Susceptible and infected proportions $s(t)$ and $i(t)$ evolve under a contact-reduction control $a(t) \in [0, \bar a]$, $\bar a \in (0,1)$:

$$
\dot s = -\beta(1-a)\,s\,i, \qquad \dot i = \big(\beta(1-a)s - \gamma\big)\,i,
$$

with contact rate $\beta > 0$, recovery rate $\gamma$ satisfying $0 < \gamma < \beta(1-\bar a)$, and initial state $(s_0, i_0)$ in the triangle $\{s, i \ge 0,\ s + i \le 1\}$. An ICU capacity $i^*$ imposes the state constraint $i(t) \le i^*$, and the set of states with $i = i^*$ is the capacity line. The **green zone** $\mathcal{G} = \{s_0 \le \phi(i_0)\}$ is the set of states that respect the constraint with no intervention, and the **yellow zone** $\mathcal{Y} = \{s_0 \le \psi(i_0)\}$ the set that can be kept below $i^*$ by some admissible control; here $\log$ is the natural logarithm, $x = \phi(i) \ge \gamma/\beta$ solves $-x + \frac{\gamma}{\beta}\log x = i - i^* + \frac{\gamma}{\beta}\log\frac{\gamma}{\beta} - \frac{\gamma}{\beta}$, and $\psi$ is defined the same way with $\gamma/\beta$ replaced by $\gamma/(\beta(1-\bar a))$. The uncontrolled trajectory of a state is its trajectory under the control $a \equiv 0$.

**Control problem.** For $(s_0, i_0) \in \mathcal{Y}$ minimize, over controls keeping $i \le i^*$,

$$
J(s_0, i_0, a) = \int_0^{\infty} l_1\big(s(t), i(t), a(t)\big)\,\mathbf{1}_{s(t) \ge \phi(i(t))}\,dt,
$$

where $\mathbf{1}_{s \ge \phi(i)}$ equals $1$ when $s \ge \phi(i)$ and $0$ otherwise, and the running cost $l_1 \ge 0$ is lower semicontinuous, nondecreasing in $a$, has convex value sets $\{l_1(s,i,a) : a \in [0,\bar a]\}$, and satisfies $l_1(s, i, 0) = 0$ on $\mathcal{Y}$. The **greedy feedback** acts only on the active boundary $\partial\mathcal{Y}^+ = \big([\frac{\gamma}{\beta}, \frac{\gamma}{\beta(1-\bar a)}] \times \{i^*\}\big) \cup \{(\psi(i), i) : 0 < i \le i^*\}$:

$$
a^*(s, i) = \Big[\Big(1 - \frac{\gamma}{\beta s}\Big)^{+} \wedge \bar a\Big]\,\mathbf{1}_{\partial\mathcal{Y}^+}(s, i),
$$

where $x^+ = \max\{x, 0\}$, $x \wedge y = \min\{x, y\}$, and $\mathbf{1}_{\partial\mathcal{Y}^+}(s, i)$ equals $1$ on $\partial\mathcal{Y}^+$ and $0$ elsewhere. The greedy policy uses the control $a(t) = a^*(s(t), i(t))$. It does nothing until the state is about to leave $\mathcal{Y}$, then applies $\bar a$ along $s = \psi(i)$ and, once $i = i^*$, the minimal control $1 - \gamma/(\beta s)$ that holds $i$ at capacity.

**Notation.** Put $c = \frac{\gamma}{\beta(1-\bar a)}$ and $\theta^* = i^* + c - c\log c$; then $\psi^{-1}(s) = \theta^* - s + c\log s$ is the value of $i$ on the boundary $s = \psi(i)$. For a state whose uncontrolled trajectory first hits the capacity line, $(s_1, i^*)$ is the hitting point, where $s_1 - s_0 - i_0 + i^* - \frac{\gamma}{\beta}\log\frac{s_1}{s_0} = 0$. For a state $(s_0, i_0) \in \mathcal{Y}$ whose uncontrolled trajectory first reaches the boundary $s = \psi(i)$, it does so at $s = s_2$, where $\log s_2 = \frac{\beta(1-\bar a)}{\gamma\bar a}\big(s_0 + i_0 - \frac{\gamma}{\beta}\log s_0 - \theta^*\big)$. For a function $f$ of the control level, $\min_{a \in (0, \bar a]} f(a)$ is the least value of $f(a)$ over all $a$ with $0 < a \le \bar a$, and $\sup_{a \in [0, \bar a]} f(a)$ is the least upper bound of $f(a)$ over all $a$ with $0 \le a \le \bar a$. $\partial_s W$ and $\partial_i W$ are the partial derivatives of $W$ with respect to $s$ and $i$.

**Theorem.** Let $W = J(\cdot, \cdot, a^*)$ be the cost of the greedy policy, and put $\tilde l_1(s, i, a) = l_1(s,i,a)/(\gamma i a)$ for $s, i > 0$ and $a \in (0, \bar a]$. If the cost per unit of control at the point where the greedy policy acts (on the capacity line, or on the boundary $s = \psi(i)$) is at most $\min_{a \in (0, \bar a]} \tilde l_1(s_0, i_0, a)$, that is, $\tilde l_1\big(s_1, i^*, 1 - \frac{\gamma}{\beta s_1}\big) \le \min_{a \in (0, \bar a]} \tilde l_1(s_0, i_0, a)$ for states outside $\mathcal{G}$ whose uncontrolled trajectory first hits the capacity line and $\tilde l_1\big(s_2, \psi^{-1}(s_2), \bar a\big) \le \min_{a \in (0, \bar a]} \tilde l_1(s_0, i_0, a)$ for states whose uncontrolled trajectory first reaches $s = \psi(i)$, then $W$ satisfies the Hamilton–Jacobi equation

$$
\sup_{a \in [0, \bar a]}\Big\{\partial_s W\,\beta(1-a)s i - \partial_i W\,\big(\beta(1-a)s - \gamma\big)i - l_1(s,i,a)\,\mathbf{1}_{s \ge \phi(i)}\Big\} = 0
$$

wherever it is differentiable.

## Expansion

Implicit differentiation of the equation for $s_1$ gives $\partial_s W = \tilde l_1(s_1, i^*, \cdot)\,(\beta s_0 - \gamma)/(\beta s_0)$ and $\partial_i W = \tilde l_1(s_1, i^*, \cdot)$. Inserting these into the Hamiltonian makes it equal to $\gamma i_0 a\,[\tilde l_1(s_1, i^*, \cdot) - \tilde l_1(s_0, i_0, a)]$, which is nonpositive under the stated condition and vanishes at $a = 0$. Combined with a comparison principle for state-constrained Hamilton–Jacobi equations, this verification shows that the greedy policy is optimal, and the condition is also necessary for that. The approach avoids the Pontryagin analysis and handles state-dependent costs.

## Sources

- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, "SIR Epidemics with State-Dependent Costs and ICU Constraints: A Hamilton–Jacobi Verification Argument and Dual LP Algorithms", Applied Mathematics & Optimization 86 (2022), 23, <https://doi.org/10.1007/s00245-022-09884-x>. Published version of arXiv:2110.11625, cited next; locators there refer to the arXiv version.
- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, *SIR Epidemics With State-Dependent Costs and ICU Constraints: A Hamilton-Jacobi Verification Argument and Dual LP Algorithms*, arXiv 2021. Section 3, Theorem 2 (item 4). <https://doi.org/10.48550/arXiv.2110.11625>
