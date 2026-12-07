# Equilibrium of the payments economy

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), let $p_{1t}$ and $p_{2t}$ be the nominal prices of goods 1 and 2, $q_t$ the
nominal price of a bond in the first-subperiod bond market, and $\boldsymbol p_t = (p_{1t}, p_{2t})$. An agent's money holding is $a^m$ and a claim to good 2 is $a^g$.

**Second subperiod** (equation (4)). For $i \in \{B, C, P\}$,

$$W^i_t(a^m_t, a^g_t) = \max_{(x_t, h_t, a^m_{t+1})\in\mathbb R^3_+}\bigl[v(x_t) - h_t + \beta V^i_{t+1}(a^m_{t+1})\bigr]$$

subject to

$$p_{2t}x_t + a^m_{t+1} \le p_{2t}(h_t + a^g_t) + a^m_t + T^m_t\mathbb I_{\{i=C\}} .$$

**First subperiod.**

- *Banker's portfolio* (5). With $\bar{\boldsymbol a}_t = (\bar a^m_t, \bar a^b_t)$ and $\bar a^g_t = a^g_t + \bar a^b_t$, $\hat W^B_t(a^m_t, a^g_t)$ is the maximum of $W^B_t(\bar a^m_t, \bar a^g_t)$ over
    $\bar{\boldsymbol a}_t \in \mathbb R_+ \times \mathbb R$ with $\bar a^m_t + q_t\bar a^b_t \le a^m_t$, with solution $\bar{\boldsymbol a}_{Bt}(a^m_t)$.

- *Consumer* (6). A consumer with money $a^m_t$ chooses $\bar y_t \ge 0$ and $\bar{\boldsymbol a}_t \in \mathbb R_+ \times \mathbb R$ to maximize $u(\bar y_t) + W^C_t(\bar{\boldsymbol a}_t)$ subject to

    $$\bar a^m_t + p_{1t}\bar y_t + q_t\bar a^b_t \le a^m_t,$$

    with solution $(\bar y_{Ct}(a^m_t), \bar{\boldsymbol a}_{Ct}(a^m_t))$.

- *Producer without a banker* (7). A producer with money $a^m_t$ and inventory $y_t$ chooses $(\tilde y_t, \tilde a^m_t) \in \mathbb R^2_+$ to maximize $W^P_t(\tilde a^m_t, \tilde a^g_t)$
    subject to

    $$\tilde a^m_t \le a^m_t + p_{1t}\tilde y_t,\qquad \tilde y_t \le y_t,\qquad \tilde a^g_t = (y_t - \tilde y_t)\underline\kappa,$$

    with solution $(\tilde y_{Pt}(y_t, a^m_t), \tilde a^m_{Pt}(y_t, a^m_t))$.

- *Producer with a banker* (8). The sale $\bar y_t$, portfolio $\bar{\boldsymbol a}_t = (\bar a^m_t, \bar a^b_t)$ and fee $k_t \ge 0$ maximize the Nash product

    $$\bigl[W^P_t(\bar a^m_t, \bar a^g_t) - W^P_t(\tilde a^m_t, \tilde a^g_t)\bigr]^\theta k_t^{1-\theta},$$

    where $\bar a^g_t = \bar a^b_t + (y_t - \bar y_t)\underline\kappa - k_t$ and $(\tilde a^m_t, \tilde a^g_t)$ is the outcome of (7), subject to

    $$\bar a^m_t + q_t\bar a^b_t \le a^m_t + p_{1t}\bar y_t,\qquad \bar y_t \le y_t,\qquad W^P_t(\tilde a^m_t, \tilde a^g_t) \le W^P_t(\bar a^m_t, \bar a^g_t),$$

    with solution $(\bar y_{Pt}, \bar{\boldsymbol a}_{Pt}, k_{Pt})(y_t, a^m_t)$.

**Beginning-of-period values** (9)–(11). With $H_t$ the distribution of money across producers,

$$V^B_t(a^m_t) = \alpha\int W^B_t\bigl[\bar a^m_{Bt}(a^m_t), \bar a^b_{Bt}(a^m_t) + k_{Pt}(\tilde a^m_t)\bigr]dH_t(\tilde a^m_t) + (1 - \alpha)W^B_t\bigl[\bar{\boldsymbol a}_{Bt}(a^m_t)\bigr],$$

$$V^C_t(a^m_t) = u[\bar y_{Ct}(a^m_t)] + W^C_t[\bar a^m_{Ct}(a^m_t), \bar a^b_{Ct}(a^m_t)],$$

$$V^P_t(a^m_t) = \max_{y_t\ge0}\bigl\{-\kappa y_t + \alpha W^P_t[\bar a^m_{Pt}, \bar a^g_{Pt}] + (1 - \alpha)W^P_t[\tilde a^m_{Pt}, \tilde a^g_{Pt}]\bigr\},$$

where the outcomes are evaluated at $(y_t, a^m_t)$ and

$$\bar a^g_{Pt} = \bar a^b_{Pt} + (y_t - \bar y_{Pt})\underline\kappa - k_{Pt},\qquad \tilde a^g_{Pt} = (y_t - \tilde y_{Pt})\underline\kappa .$$

The solution of the last problem is $y_{Pt}(a^m_t)$.

**Aggregates.** With $F_{it}$ the distribution of money of type $i$ at the start of period $t$, let $A^m_{it+1} = \int a^m_{it+1}dF_{it}$, $\bar A^k_{Bt} = \int\bar a^k_{Bt}dF_{Bt}$ and
$\bar A^k_{Ct} = \int\bar a^k_{Ct}dF_{Ct}$ for $k \in \{m, b\}$, and $\bar Y_{Ct} = \int\bar y_{Ct}dF_{Ct}$. For producers, with outcomes at $(y_{Pt}(a^m), a^m)$,

$$\bar A^k_{Pt} = \alpha\int\bar a^k_{Pt}\,dF_{Pt},\qquad \tilde A^m_{Pt} = (1 - \alpha)\int\tilde a^m_{Pt}\,dF_{Pt},$$

$$\bar Y_{Pt} = \alpha\int\bar y_{Pt}\,dF_{Pt},\qquad \tilde Y_{Pt} = (1 - \alpha)\int\tilde y_{Pt}\,dF_{Pt} .$$

**Definition 1.** An *equilibrium* is a sequence of prices $\{\boldsymbol p_t, q_t\}_{t\in\mathbb T}$, end-of-period money holdings $\{a^m_{it+1}\}$, and first-subperiod production,
supply, consumption, portfolios and fees, such that for all $t \in \mathbb T$:

1. taking prices and the bargaining protocol as given, the end-of-period money holdings solve (4) for each type;
2. the first-subperiod asset holdings and fees solve (5)–(8);
3. beginning-of-period production $y_{Pt}(\cdot)$ solves (11);
4. all Walrasian markets clear:

    $$\Bigl[\sum_iA^m_{it+1} - M_{t+1}\Bigr]\mathbb I_{\{\max\boldsymbol p_t<\infty\}} = 0,\qquad \sum_i\bar A^b_{it} = 0,\qquad \bar Y_{Ct} = \bar Y_{Pt} + \tilde Y_{Pt},$$

    $$\Bigl[\tilde A^m_{Pt} + \sum_i\bar A^m_{it} - M_t\Bigr]\mathbb I_{\{\max\boldsymbol p_t<\infty\}} = 0 .$$

An equilibrium is *monetary* if $\max\boldsymbol p_t < \infty$ for every $t$, and *nonmonetary* otherwise.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 3.2, equations (4)–(11) and Definition 1 (pp.1183–1186).
