# Universal bounds on SIR total incidence

This page asks how small and how large the total number of infections in the SIR model can be. The rate of infectious contacts is reduced by an arbitrary time-dependent intervention whose total cost over time is finite.

Consider the SIR model with a time-dependent intervention $u(t) \in [0,1]$ that reduces the rate of infectious contacts,

$$
S' = -\beta (1 - u) S I, \qquad I' = \beta (1 - u) S I - \gamma I, \qquad \beta, \gamma > 0,\quad R_0 = \beta/\gamma > 1,
$$

with $S(0), I(0) > 0$ and $S(0) + I(0) \le 1$. Interventions are piecewise continuous functions $u : [0,\infty) \to [0,1]$, and the cost of an intervention is $\|u\|_1 = \int_0^\infty u(t)\, dt$. Write $(S_u, I_u)$ for the solution under the intervention $u$, and $S_u(\infty) = \lim_{t \to \infty} S_u(t)$ for the final susceptible fraction. The **total incidence** is $S(0) - S_u(\infty)$, the fraction ever infected after time $0$. As a fraction of the initial susceptibles, it is $1 - S_u(\infty)/S(0)$.

The final susceptible fraction without intervention ($u = 0$) is $S_0(\infty)$. It is the unique solution $x$ in the interval $(0, \gamma/\beta)$ of the equation $x - (\gamma/\beta) \log x = S(0) + I(0) - (\gamma/\beta) \log S(0)$.

**Theorem (bounds).** For any intervention with finite cost $\|u\|_1 < \infty$, the total incidence, as a fraction of the initial susceptibles, lies between $1 - \gamma/(\beta S(0))$ and $1 - S_0(\infty)/S(0)$, where $S_0(\infty)$ is the final susceptible fraction without intervention.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Final size of the Kermack–McKendrick epidemic](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size.md)

## Proof depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Final size of the Kermack–McKendrick epidemic](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size.md)

## Expansion

If $S(0) > \gamma/\beta$, then for every piecewise continuous intervention with finite budget herd immunity ($S \le \gamma/\beta$) is reached in finite time, with $t_H(u) \le \|u\|_1 + \frac{\log((\beta/\gamma) S(0))}{\beta I(0)} e^{\gamma\|u\|_1}$.

## Sources

- Tom Britton, Lasse Leskelä, "Optimal Intervention Strategies for Minimizing Total Incidence During an Epidemic", SIAM Journal on Applied Mathematics 83 (2023), 354–373, <https://doi.org/10.1137/22m1504433>. Published version of arXiv:2202.07780, cited next; locators there refer to the arXiv version.
- Tom Britton, Lasse Leskelä, "Optimal intervention strategies for minimizing total incidence during an epidemic", arXiv (2022). Theorem 2. <https://doi.org/10.48550/arXiv.2202.07780>
