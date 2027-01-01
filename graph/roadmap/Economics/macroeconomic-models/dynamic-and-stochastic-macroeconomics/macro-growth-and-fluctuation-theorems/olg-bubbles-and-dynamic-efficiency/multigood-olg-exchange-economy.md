# Multigood overlapping-generations exchange economy

An overlapping-generations exchange economy has a new generation born every period, each living finitely many periods and trading finitely many perishable goods with the generations alive at the same time, plus an initial old generation alive only at the start.

**Setting.** Dates are $t\in\{1,2,\dots\}$ and there are $\ell\ge1$ perishable goods per date, so date-$t$ bundles lie in $\mathbb{R}^{\ell}_{+}$. Following Balasko and Shell, lifetimes are normalized to two periods. (Suppose that longer lifetimes are uniformly bounded, and group the dates into blocks at least as long as the bound. Then every life lies in one block or in two successive ones. In this form of the model some consumers live in one block only, and each consumer has goods and utility only for the dates at which it is alive.)

**Definition (OLG exchange economy).** An economy $\mathcal{E}$ consists of finitely many consumers $h\in H_t$ in each generation $t\ge0$. A consumer of generation $t\ge1$ lives at dates $t$ and $t+1$, has endowment $\omega^h=(\omega^h_t,\omega^h_{t+1})\in\mathbb{R}^{2\ell}_{+}\setminus\{0\}$ and a continuous, strictly increasing, quasi-concave utility $u^h$ on $\mathbb{R}^{2\ell}_{+}$; a consumer of generation $0$ lives only at date $1$ with endowment $\omega^h_1$ and utility over $\mathbb{R}^{\ell}_{+}$.

- An allocation $x=(x^h)$ is feasible if at every date the consumption of those alive equals their endowments, where $H_0$ consumers appear only at date $1$:

    $$
    \sum_{h\in H_{t-1}}x^h_t+\sum_{h\in H_t}x^h_t=\sum_{h\in H_{t-1}}\omega^h_t+\sum_{h\in H_t}\omega^h_t,\qquad t\ge1.
    $$

- A competitive equilibrium is a price sequence $p=(p_t)_{t\ge1}$ with $p_t\in\mathbb{R}^{\ell}_{++}$ and a feasible allocation in which each consumer of generation $t\ge1$ maximizes $u^h$ subject to $p_t\cdot x^h_t+p_{t+1}\cdot x^h_{t+1}\le p_t\cdot\omega^h_t+p_{t+1}\cdot\omega^h_{t+1}$, and each initial old consumer maximizes subject to $p_1\cdot x^h_1\le p_1\cdot\omega^h_1$. This is the nonmonetary model. A monetary extension must specify the money stock, asset holding and resale budgets (or a complete fiscal transfer sequence), and market clearing for money as well as goods.
- A feasible allocation is Pareto optimal if no feasible allocation makes every consumer weakly better off and some consumer strictly better off.

The economy is stationary when every generation $t\ge1$ is a time shift of generation $1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Balasko and Shell (1980), The overlapping-generations model, I: The case of pure exchange without money, Journal of Economic Theory 23(3), 281-306](https://doi.org/10.1016/0022-0531(80)90013-7)
- [Shell (1971), Notes on the Economics of Infinity, Journal of Political Economy 79(5), 1002-1011](https://doi.org/10.1086/259811)
