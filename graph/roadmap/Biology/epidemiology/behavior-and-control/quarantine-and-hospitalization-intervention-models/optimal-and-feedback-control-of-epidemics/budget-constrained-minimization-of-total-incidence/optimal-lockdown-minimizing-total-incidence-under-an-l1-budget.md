# Optimal lockdown minimizing total SIR incidence under an $L^1$ budget

Consider the SIR model with a time-dependent intervention $u(t) \in [0,1]$ that reduces the rate of infectious contacts,

$$
S' = -\beta (1 - u) S I, \qquad I' = \beta (1 - u) S I - \gamma I, \qquad \beta, \gamma > 0,\quad R_0 = \beta/\gamma > 1,
$$

with $S(0), I(0) > 0$ and $S(0) + I(0) \le 1$. On $[0,\infty)$ take $u$ piecewise continuous (only finitely many discontinuities on each compact interval and finite one-sided limits wherever applicable) with finite integral $\|u\|_1 = \int_0^\infty u(t)\,dt$. We use the integral form of the equations: $S,I$ are continuous, the infection rate $\beta(1-u)SI$ is integrable on each $[0,t]$, and the change in each state variable from $0$ to $t$ is the integral of its right-hand side. For every such $u$ there is a unique value $S_u(\infty)$ attained as the limit of $S$ by a solution from the given initial state. The **total incidence** is $S(0) - S_u(\infty)$, the fraction ever infected after time $0$.

For the optimization, fix a budget $c_1 > 0$ and a cap $0 < c_{\max} \le 1$. An intervention is admissible if $\|u\|_1 \le c_1$ and $u(t) \le c_{\max}$ almost everywhere. A zero budget would make all the proposed blocks empty, so their start could not be unique.

**Theorem (optimal intervention).** For any initial state with $S(0), I(0) > 0$, total incidence over all admissible interventions is minimized by a **wait–suppress–relax** intervention

$$
u(t) = \begin{cases} 0, & t \in [0, t_1], \\ c_{\max}, & t \in (t_1, t_2], \\ 0, & t > t_2, \end{cases}
$$

with level $c_{\max}$, duration $t_2 - t_1 = c_1 / c_{\max}$, and a uniquely determined start time $t_1 \ge 0$.

**Theorem (bounds).** For any intervention with finite cost $\|u\|_1 < \infty$, irrespective of the optimization constraints,

$$
1 - \frac{\gamma}{\beta S(0)} \le \frac{S(0)-S_u(\infty)}{S(0)} \le 1 - \frac{S_0(\infty)}{S(0)},
$$

where $S_0(\infty)$ is the final susceptible fraction without intervention.

## Remarks

The source's claims beyond the statement above.

The roadmap attributes this proof outline to Britton and Leskelä, arXiv:2202.07780, Propositions 3, 4 and 6 and Lemmas 5, 7 and 8 (not read; unverified).

If $S(0) > \gamma/\beta$, then for every piecewise continuous intervention with finite budget herd immunity ($S \le \gamma/\beta$) is reached in finite time, with $t_H(u) \le \|u\|_1 + \frac{\log((\beta/\gamma) S(0))}{\beta I(0)} e^{\gamma\|u\|_1}$, and the tails $\int_T^\infty I_u$ decay exponentially and uniformly over the budget class. This lets the infinite-horizon problem be truncated to a finite horizon. On that horizon, any control can be quantized into a bang-bang control with the same $L^1$ norm whose trajectories differ by $O(\beta b h e^{(\beta+\gamma)t})$. Among bang-bang controls, merging scattered suppression intervals into one contiguous block at maximal level, and moving it to the right time, never increases the final size. A monotonicity lemma (adding suppression after the original control ends raises $S(\infty)$) and the inverse of $x \mapsto x - \rho^{-1}\log x$ make this exchange argument precise.

## Sources

- Tom Britton, Lasse Leskelä, "Optimal Intervention Strategies for Minimizing Total Incidence During an Epidemic", SIAM Journal on Applied Mathematics 83 (2023), 354–373 (not read; unverified). [Journal article](https://epubs.siam.org/doi/10.1137/22M1504433). The theorem numbers below refer to the preprint.
- Tom Britton, Lasse Leskelä, "Optimal intervention strategies for minimizing total incidence during an epidemic", [arXiv:2202.07780](https://arxiv.org/abs/2202.07780) (2022), Theorems 1 and 2, Propositions 3, 4 and 6, Lemmas 5, 7 and 8 (not read; unverified).
