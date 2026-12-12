# Growth model with an endogenous climate tipping hazard

In the model of van der Ploeg and de Zeeuw, labour-augmenting technical progress grows at rate $\bar g$, so labour efficiency is $A(t) = e^{\bar g t}$, and $P$ is the stock of atmospheric carbon. A climate catastrophe occurs at an unknown date $T > 0$ and lowers total factor productivity gradually:

$$
B(t) = 1 \ (t < T), \qquad B(t) = 1 - \Delta\big[1 - e^{-\varphi(t - T)}\big] \ (t \ge T), \qquad 0 < \Delta < 1,\ \varphi > 0.
$$

The size $\Delta$ and the speed $\varphi$ of the drop are known; its date is not. The date has hazard rate $H(P)$, which increases with the carbon stock: given that the tip has not occurred by $t$, the probability that it occurs in $(t, t + \Delta t)$ is approximately $H(P(t))\Delta t$.

Output is $Q = e^{-\chi P} B\, G(K, F, X, AL)$ with $\chi > 0$ and $G$ concave with constant returns to scale, where $K$ is capital, $F$ fossil fuel use, $X$ renewable energy and $L = 1$ labour. Extracting a unit of fossil fuel costs $d_F > 0$ units of output and producing a unit of renewable energy costs $d_X > 0$. With consumption $C$ and depreciation rate $\delta > 0$,

$$
\dot K = e^{-\chi P} B\, G(K, F, X, AL) - d_F F - d_X X - C - \delta K, \qquad \dot P = \frac{F}{A} - \gamma P,
$$

with initial values $K(0) = K_0$ and $P(0) = P_0$ and carbon decay rate $\gamma > 0$. Here fossil fuel use is measured in carbon, and emissions per unit fall at the rate $\bar g$ along the balanced growth trajectory. The planner maximizes the expected value of $W = \int_0^\infty e^{-\bar\rho t} U(C(t))\, dt$, with pure time preference $\bar\rho > 0$ and $U$ concave with constant elasticity of intertemporal substitution $1/\eta > 0$. The *social cost of carbon* is the present value of all future global warming damages caused by emitting one more ton of carbon now.

*Formalization note.* The declaration does not state the definition of the social cost of carbon given above.

## Sources

- F. van der Ploeg and A. de Zeeuw, "Climate tipping and economic growth: precautionary capital and the price of carbon", *Journal of the European Economic Association* 16(5):1577–1617, 2018, <https://doi.org/10.1093/jeea/jvx036>; author's accepted manuscript (Oxford repository, labelled accepted manuscript, third revision June 2017), read from page images: Section 2, equations (1)–(4) and footnote 9, and the definition of the social cost of carbon in Section 3.
