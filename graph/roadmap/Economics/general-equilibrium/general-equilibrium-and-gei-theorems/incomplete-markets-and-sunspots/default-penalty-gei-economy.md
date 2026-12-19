# GEI economy with default penalties

In an economy with default, sellers of assets may deliver less than promised, paying a utility penalty proportional to the real value of the shortfall; promises are pooled and buyers receive the pool's average delivery rate.

**Setting.** Two periods, states $s=1,\dots,S$ at date $1$, $L$ goods per spot market, households $h=1,\dots,H$ with endowments $e^h\gg 0$ and utilities $u^h$ continuous, strictly increasing and concave. Asset $j=1,\dots,J$ promises the bundle $A^j_s\in\mathbb{R}^L_+\setminus\{0\}$ in state $s$. Fix a reference bundle $v_s\in\mathbb{R}^L_{++}$ for each state.

**Definition (default and pools).** Household $h$ buys $\theta^h_j\ge 0$ and sells $\varphi^h_j\ge 0$ units of asset $j$. In state $s$ it delivers money $D^h_{sj}\in[0,\,p_s\cdot A^j_s\,\varphi^h_j]$ and suffers the penalty $\lambda^h_{sj}\ge 0$ per unit of real default, with payoff

$$
u^h(x^h)-\sum_{s=1}^{S}\sum_{j=1}^{J}\lambda^h_{sj}\,\frac{p_s\cdot A^j_s\,\varphi^h_j-D^h_{sj}}{p_s\cdot v_s}.
$$

Each asset is a pool: buyers receive $K_{sj}\,p_s\cdot A^j_s$ per unit held, where the delivery rate satisfies

$$
K_{sj}=\frac{\sum_h D^h_{sj}}{\sum_h p_s\cdot A^j_s\,\varphi^h_j}\qquad\text{whenever}\ \sum_h\varphi^h_j>0 .
$$

**Conventions.** When an asset is not traded, $K_{sj}\in[0,1]$ is an expectation fixed by the refinement of the source: the limit of economies in which an external agent sells a vanishing amount of every asset and delivers in full. Fix individual short-sale limits $Q_j^h<\infty$ and require $0\le\varphi_j^h\le Q_j^h$. Given positive spot prices $p_s$ and asset prices $q$, require $p_0\cdot(x_0^h-e_0^h)\le q\cdot(\varphi^h-\theta^h)$ at date zero and $p_s\cdot(x_s^h-e_s^h)\le\sum_j(K_{sj}(p_s\cdot A_s^j)\theta_j^h-D_{sj}^h)$ at each successor state. An equilibrium requires optimal choices within these constraints, goods and asset clearing, and the delivery-rate and refinement conditions above.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Dubey, P., Geanakoplos, J. and Shubik, M. (2005). Default and Punishment in General Equilibrium. Econometrica 73, 1-37.](https://doi.org/10.1111/j.1468-0262.2005.00563.x)
