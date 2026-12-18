# Samuelson consumption-loan economy

The Samuelson consumption-loan economy is the pure exchange overlapping generations economy of Samuelson (1958), in its two-period form. Time is discrete, $t = 1, 2, \dots$. Generation $t \ge 1$ is born at date $t$, lives at dates $t$ and $t + 1$, and has $N_t = N_1 (1 + n)^{t-1}$ members, where $n > -1$ is the population growth rate. At date $1$ there are also $N_0 = N_1 / (1 + n)$ initial old, who live at date $1$ only. There is one perishable good. Every member of generation $t \ge 1$ receives endowment $e_1 > 0$ when young and $e_2 \ge 0$ when old, and has utility $u(c_1^t, c_2^t)$ of consumption when young and old, where $u$ is continuously differentiable, strictly increasing and strictly quasi-concave. Each initial old member receives $e_2$ and cares only about date-$1$ consumption $c_2^0$.

- **Feasibility.** An allocation is feasible when, at every date $t \ge 1$,

    $$
    N_t c_1^t + N_{t-1} c_2^{t-1} \le N_t e_1 + N_{t-1} e_2 .
    $$

- **Stationary allocations.** A stationary allocation gives every generation $t \ge 1$ the same bundle $(c_1, c_2)$ and gives each initial old member the same old-age consumption $c_2^0 = c_2$; dividing the feasibility condition by $N_t$, it is feasible exactly when

    $$
    c_1 + \frac{c_2}{1 + n} \le e_1 + \frac{e_2}{1 + n}.
    $$

- **Autarky.** In the autarkic allocation every individual consumes the endowment; its interest factor is the marginal rate of substitution $1 + r_a = u_1(e_1, e_2) / u_2(e_1, e_2)$, the gross return at which the young would neither borrow nor lend.
- **Money.** A monetary economy adds a fixed stock $M > 0$ of fiat money, held by the initial old at date $1$. Given positive price levels $P_t$, a young member of generation $t$ chooses real balances $m \ge 0$ to maximize $u(e_1 - m, e_2 + m P_t / P_{t+1})$, and a monetary equilibrium is a sequence $(P_t)$ at which aggregate money demand $N_t m_t P_t$ equals $M$ at every date.

## Sources

- Paul A. Samuelson, "An Exact Consumption-Loan Model of Interest with or without the Social Contrivance of Money", *Journal of Political Economy* 66(6):467–482, 1958, [doi:10.1086/258100](https://doi.org/10.1086/258100).
