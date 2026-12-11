# Peak warming at the stationary point when warming is linear in cumulative emissions

Consider the climate–economy model of Dietz and Venmans. Cumulative CO₂ emissions $S$ and warming $T$ evolve by

$$
\dot S = E, \qquad \dot T = \varepsilon(\zeta S - T),
$$

with emissions flow $E$, transient climate response to cumulative emissions $\zeta > 0$ and adjustment rate $\varepsilon > 0$. Population $L = e^{nt}$ grows at rate $n$, labour-augmenting productivity at rate $g$, and with effective labour $\hat L = e^{(n+g)t}$ and capital per effective worker $\hat k$, output is

$$
Q = \hat L\, f(\hat k)\, \exp\!\Big(-\frac{\gamma}{2}T^2 + \phi E - \frac{\varphi}{2}E^2\Big), \qquad \gamma, \phi, \varphi > 0,
$$

with positive and diminishing returns to capital and labour and the Inada conditions; capital per effective worker follows $\dot{\hat k} = \hat q - \hat c - (\delta + n + g)\hat k$, where $\hat q = Q/\hat L$ and $\hat c$ are output and consumption per effective worker and $\delta$ is the depreciation rate of capital. Below, $q = Q/L$ is output per capita. A planner chooses consumption per capita $c$ and emissions to maximize $\int_0^\infty e^{(n-\rho)t}\, c^{1-\eta}/(1-\eta)\, dt$, with $\eta > 0$, $\eta \ne 1$, and $\rho > n$.

The reduction uses approximations, which the analysis takes as assumptions: (i) the marginal welfare cost of warming $c^{-\eta} q \gamma T$ is constant over the short adjustment period, so the shadow price of temperature equals $c^{-\eta} q\gamma T/(\rho - n + \varepsilon)$; (ii) the growth rate $\vartheta = \dot S/S$ of cumulative emissions is constant over that period, so $T = \varepsilon \zeta S/(\varepsilon + \vartheta)$; (iii) the economy is on a balanced growth path throughout, with output per capita net of damages and abatement costs growing at a constant rate $\tilde g$ and a constant savings rate; (iv) initial capital per effective worker is close to its steady state. Under these assumptions the planner's first-order conditions reduce to the linear equation

$$
\ddot S = a \dot S + b S - c, \qquad a = \rho - n + (\eta - 1)\tilde g, \quad b = \frac{\varepsilon^2 \zeta^2 \gamma}{(\rho - n + \varepsilon)(\varepsilon + \vartheta)\varphi}, \quad c = a\,\frac{\phi}{\varphi}.
$$

**Theorem.** Under assumptions (i)–(iv), at the stationary point of this reduced system, where $\vartheta = 0$ and $\tilde g = g$, cumulative emissions equal

$$
S^\ast = \frac{\rho - n + \varepsilon}{\varepsilon} \cdot \frac{[\rho - n + (\eta - 1) g]\,\phi}{\zeta^2 \gamma},
$$

and optimal peak warming is

$$
T^\ast = \zeta S^\ast = \frac{\rho - n + \varepsilon}{\varepsilon} \cdot \frac{[\rho - n + (\eta - 1) g]\,\phi}{\zeta \gamma}.
$$

Peak warming does not depend on the slope $\varphi$ of the marginal abatement cost curve: it rises one for one with the marginal cost $\phi$ of eliminating the last unit of emissions, and falls one for one with $\zeta$ and with $\gamma$. When $\varepsilon$ is large relative to $\rho - n$, the delay factor $(\rho - n + \varepsilon)/\varepsilon$ is close to $1$. The source calls $T^\ast$ optimal peak warming. Which solutions of the reduced equation converge to $S^\ast$ is treated on [solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md): with $\tilde g = g$ and $\vartheta = 0$, the bounded solutions converge to $S^\ast$. Optimality of that path is not claimed here.

## Depends on

- [The cumulative-emissions climate–economy model and its first-order conditions](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md)

## Proof depends on

None.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 2 (equations (2)–(10), the balanced-growth assumption), Section 3 (necessary conditions (12)–(15), Assumptions 1 and 2, equations (16)–(27)), Proposition 1 (equation (28)) and Table 3.
