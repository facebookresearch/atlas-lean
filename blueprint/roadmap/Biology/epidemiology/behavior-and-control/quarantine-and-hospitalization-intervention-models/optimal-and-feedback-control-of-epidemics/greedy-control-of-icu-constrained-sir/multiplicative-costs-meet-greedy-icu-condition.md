# Multiplicative costs meet greedy ICU condition

This page asks which running costs satisfy the cost-per-unit-control condition on which the Hamilton–Jacobi verification of the greedy contact-reduction policy for an ICU-constrained SIR epidemic model rests. It looks at costs proportional to the control with a state-dependent price.

**Model.** Susceptible and infected proportions $s(t)$ and $i(t)$ evolve under a contact-reduction control $a(t) \in [0, \bar a]$, $\bar a \in (0,1)$:

$$
\dot s = -\beta(1-a)\,s\,i, \qquad \dot i = \big(\beta(1-a)s - \gamma\big)\,i,
$$

with contact rate $\beta > 0$, recovery rate $\gamma$ satisfying $0 < \gamma < \beta(1-\bar a)$, and initial state $(s_0, i_0)$ in the triangle $\{s, i \ge 0,\ s + i \le 1\}$. An ICU capacity $i^*$ imposes the state constraint $i(t) \le i^*$, and the set of states with $i = i^*$ is the capacity line. The **green zone** $\mathcal{G} = \{s_0 \le \phi(i_0)\}$ is the set of states that respect the constraint with no intervention, and the **yellow zone** $\mathcal{Y} = \{s_0 \le \psi(i_0)\}$ the set that can be kept below $i^*$ by some admissible control; here $\log$ is the natural logarithm, $x = \phi(i) \ge \gamma/\beta$ solves $-x + \frac{\gamma}{\beta}\log x = i - i^* + \frac{\gamma}{\beta}\log\frac{\gamma}{\beta} - \frac{\gamma}{\beta}$, and $\psi$ is defined the same way with $\gamma/\beta$ replaced by $\gamma/(\beta(1-\bar a))$. The uncontrolled trajectory of a state is its trajectory under the control $a \equiv 0$. The running cost $l_1(s, i, a) \ge 0$ is the cost per unit time of applying control level $a$ in state $(s, i)$.

**Notation.** Put $c = \frac{\gamma}{\beta(1-\bar a)}$ and $\theta^* = i^* + c - c\log c$; then $\psi^{-1}(s) = \theta^* - s + c\log s$ is the value of $i$ on the boundary $s = \psi(i)$. For a state whose uncontrolled trajectory first hits the capacity line, $(s_1, i^*)$ is the hitting point, where $s_1 - s_0 - i_0 + i^* - \frac{\gamma}{\beta}\log\frac{s_1}{s_0} = 0$. For a state $(s_0, i_0) \in \mathcal{Y}$ whose uncontrolled trajectory first reaches the boundary $s = \psi(i)$, it does so at $s = s_2$, where $\log s_2 = \frac{\beta(1-\bar a)}{\gamma\bar a}\big(s_0 + i_0 - \frac{\gamma}{\beta}\log s_0 - \theta^*\big)$. For a function $f$ of the control level, $\min_{a \in (0, \bar a]} f(a)$ is the least value of $f(a)$ over all $a$ with $0 < a \le \bar a$.

**Cost-per-unit-control condition.** Put $\tilde l_1(s, i, a) = l_1(s,i,a)/(\gamma i a)$ for $s, i > 0$ and $a \in (0, \bar a]$. The condition asks that $\tilde l_1\big(s_1, i^*, 1 - \frac{\gamma}{\beta s_1}\big) \le \min_{a \in (0, \bar a]} \tilde l_1(s_0, i_0, a)$ for every state $(s_0, i_0) \in \mathcal{Y}$ outside $\mathcal{G}$ whose uncontrolled trajectory first hits the capacity line, and $\tilde l_1\big(s_2, \psi^{-1}(s_2), \bar a\big) \le \min_{a \in (0, \bar a]} \tilde l_1(s_0, i_0, a)$ for every state $(s_0, i_0) \in \mathcal{Y}$ whose uncontrolled trajectory first reaches the boundary $s = \psi(i)$.

**Proposition.** This condition holds for state-dependent costs $l_1 = \lambda(s,i)\,a$ with $\lambda \ge 0$ uniformly continuous, nondecreasing in $s$, and with $\lambda(s,i)/i$ nonincreasing in $i$ (for example $\lambda i^{\eta} a$ with a constant $\lambda \ge 0$ and $0 \le \eta \le 1$), where $\lambda(s, i)$ is a function of the state.

## Sources

- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, "SIR Epidemics with State-Dependent Costs and ICU Constraints: A Hamilton–Jacobi Verification Argument and Dual LP Algorithms", Applied Mathematics & Optimization 86 (2022), 23, <https://doi.org/10.1007/s00245-022-09884-x>. Published version of arXiv:2110.11625, cited next; locators there refer to the arXiv version.
- Lorenzo Freddi, Dan Goreac, Juan Li, Boxiang Xu, *SIR Epidemics With State-Dependent Costs and ICU Constraints: A Hamilton-Jacobi Verification Argument and Dual LP Algorithms*, arXiv 2021. Section 3, Example 2. <https://doi.org/10.48550/arXiv.2110.11625>
