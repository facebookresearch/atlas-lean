# Optimal SIR lockdown under an L1 budget

This page asks how to shape and time a lockdown in the SIR model so that as few people as possible are ever infected. The lockdown has a limit on its total cost over time and a limit on its maximal level.

Consider the SIR model with a time-dependent intervention $u(t) \in [0,1]$ that reduces the rate of infectious contacts,

$$
S' = -\beta (1 - u) S I, \qquad I' = \beta (1 - u) S I - \gamma I, \qquad \beta, \gamma > 0,\quad R_0 = \beta/\gamma > 1,
$$

with $S(0), I(0) > 0$ and $S(0) + I(0) \le 1$. Write $(S_u, I_u)$ for the solution under the intervention $u$, and $S_u(\infty) = \lim_{t \to \infty} S_u(t)$ for the final susceptible fraction. The **total incidence** is $S(0) - S_u(\infty)$, the fraction ever infected after time $0$. Interventions are piecewise continuous functions $u : [0,\infty) \to [0,1]$ and have a linear cost budget $\|u\|_1 = \int_0^\infty u(t)\, dt \le c_1$ and a maximal level $\|u\|_\infty = \sup_{t \ge 0} u(t) \le c_{\max}$, where $0 < c_{\max} \le 1$ and $c_1 > 0$ (for $c_1 = 0$ the only admissible intervention is $u = 0$, which every start time produces, so $t_1$ would not be determined). The interventions that meet both constraints are the **admissible** interventions.

**Theorem (optimal intervention).** For any initial state with $S(0), I(0) > 0$, total incidence over all admissible interventions is minimized by a **wait–suppress–relax** intervention

$$
u(t) = \begin{cases} 0, & t \in (0, t_1], \\ c_{\max}, & t \in (t_1, t_2], \\ 0, & t > t_2, \end{cases}
$$

with level $c_{\max}$, duration $t_2 - t_1 = c_1 / c_{\max}$, and a uniquely determined start time $t_1$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Final size of the Kermack–McKendrick epidemic](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size.md)

## Expansion

If $S(0) > \gamma/\beta$, then for every piecewise continuous intervention with finite budget herd immunity ($S \le \gamma/\beta$) is reached in finite time, with $t_H(u) \le \|u\|_1 + \frac{\log((\beta/\gamma) S(0))}{\beta I(0)} e^{\gamma\|u\|_1}$, and the tails $\int_T^\infty I_u$ decay exponentially and uniformly over the budget class. This lets the infinite-horizon problem be truncated to a finite horizon. On that horizon, any control can be quantized into a bang-bang control with the same $L^1$ norm whose trajectories differ by $O(\beta b h e^{(\beta+\gamma)t})$. Among bang-bang controls, merging scattered suppression intervals into one contiguous block at maximal level, and moving it to the right time, never increases the final size. A monotonicity lemma (adding suppression after the original control ends raises $S(\infty)$) and the inverse of $x \mapsto x - \rho^{-1}\log x$ make this exchange argument precise.

## Sources

- Tom Britton, Lasse Leskelä, "Optimal Intervention Strategies for Minimizing Total Incidence During an Epidemic", SIAM Journal on Applied Mathematics 83 (2023), 354–373, <https://doi.org/10.1137/22m1504433>. Published version of arXiv:2202.07780, cited next; locators there refer to the arXiv version.
- Tom Britton, Lasse Leskelä, "Optimal intervention strategies for minimizing total incidence during an epidemic", arXiv (2022). Theorem 1. <https://doi.org/10.48550/arXiv.2202.07780>
