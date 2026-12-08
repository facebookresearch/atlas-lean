# Cash-in-advance economy with an interest-rate peg

Households own trees with exogenous state-contingent dividends $y_t$, sell $g_t < y_t$ to the government, pay lump-sum taxes
$\tau_t$, and trade money $M_t$ and real and nominal Arrow–Debreu securities at prices $m_t$ and $n_t$; purchases of consumption
must be paid in cash, $p_tc_t \le M_t$. Utility is $\mathbb{E}_s\sum_{t\ge s}\beta^{t-s}u(c_t)$ with $\beta \in (0, 1)$ and $u$ increasing, concave and satisfying the Inada conditions, and households satisfy their
dynamic budget constraints and a no-Ponzi condition. Monetary policy pegs the nominal interest rate $i_t$ to an exogenous,
bounded, strictly positive sequence, with $(1 + i_t)^{-1} = \int n_t\,de_{t+1}$ and $(1 + r_t)^{-1} = \int m_t\,de_{t+1}$, the integrals running over next-period states given $e^t$. In equilibrium
$y_t = c_t + g_t$ and initial government liabilities $v_s = w_s + W_s/p_s$, where $w_s$ and $W_s$ are the real and nominal claims on the
government that households hold at the start of period $s$, equal the market value of future taxes plus seignorage $M_t i_t/(p_t(1+i_t))$
minus spending, where uncertainty is an exogenous process $(e_t)$, $e^t$ is its history to $t$; histories have conditional density $f(e^t \mid e^s)$,
the prices $m_j$ already carry these probabilities ($m_t = \beta(\lambda_{t+1}/\lambda_t)f(e_{t+1} \mid e^t)$), and the integral is over histories
$e^t$ with no further weight:

$$v_s = \sum_{t\ge s}\int\Bigl(\tau_t + \frac{M_t}{p_t}\frac{i_t}{1 + i_t} - g_t\Bigr)\Bigl(\prod_{j=s}^{t-1}m_j\Bigr)de^t .$$

A *Ricardian policy* specifies taxes and government asset positions satisfying the government's dynamic and intertemporal
budget constraints for every price sequence; a *non-Ricardian policy* satisfies the dynamic constraint for every price
sequence but the intertemporal constraint only for some. A *rational expectations equilibrium* consists of a policy of either
kind, prices, endowments, household choices and multipliers ($\lambda_t$ on the household budget constraint, $\mu_t$ on the cash-in-advance
constraint) satisfying the household optimality conditions, the cash
constraint, the asset pricing relations, the intertemporal budget constraint above and market clearing.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Niepelt, "The fiscal myth of the price level", *Quarterly Journal of Economics* 119(1):277–300, 2004, <https://doi.org/10.1162/003355304772839597>, Section III: equations (2)–(12), Definitions 1 and 2.
