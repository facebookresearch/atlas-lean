# Growth model with an endogenous climate tipping hazard

In the model of van der Ploeg and de Zeeuw, labour-augmenting technical progress grows at rate $\bar g > 0$, so labour efficiency is $A(t) = e^{\bar g t}$, and $P$ is the stock of atmospheric carbon. If a climate catastrophe occurs at a finite date $T > 0$, it lowers total factor productivity gradually:

$B(t) = 1 \ (t < T), \qquad B(t) = 1 - \Delta\big[1 - e^{-\varphi(t - T)}\big] \ (t \ge T), \qquad 0 < \Delta < 1,\ \varphi > 0.$

The date has hazard rate $H(P)$, where $H$ is nonnegative, continuous and strictly increasing on $[0, \infty)$. Along a nonnegative carbon path $P$ with locally integrable hazard, the possibly infinite date has survival function $S_P(t) = e^{-\int_0^t H(P(s))\,ds}$ for $t \ge 0$, and its finite part has density $f_P(t) = H(P(t))\,S_P(t)$.

Output is $Q = e^{-\chi P} B\, G(K, F, X, AL)$ with $\chi > 0$ and $G$ concave with constant returns to scale on the nonnegative orthant, where $K$ is capital, $F$ fossil fuel use, $X$ renewable energy and $L = 1$ labour. Extracting a unit of fossil fuel costs $d_F > 0$ units of output and producing a unit of renewable energy costs $d_X > 0$. Fossil fuel use is measured in carbon. Let $C$ be consumption, $\delta > 0$ the depreciation rate, $\gamma > 0$ the carbon decay rate, and $K_0 \ge 0$ and $P_0 \ge 0$ the initial capital and carbon stocks. A feasible path for a tipping date $T > 0$ consists of $K$, $P$, $F$, $X$ and $C$, measurable on $[0, \infty)$, with $K$, $P$, $F$ and $X$ nonnegative and $C$ positive there, $K(0) = K_0$, $P(0) = P_0$, and, for every $t \ge 0$, both integrands below integrable on $[0, t]$ and

$K(t) = K_0 + \int_0^t \big(e^{-\chi P} B\, G(K, F, X, A) - d_F F - d_X X - C - \delta K\big)\, ds, \qquad P(t) = P_0 + \int_0^t \Big(\frac{F}{A} - \gamma P\Big)\, ds.$

A feasible path without a tip satisfies the same conditions with $B = 1$ throughout.

Let $\bar\rho > 0$ be the rate of pure time preference, and let $U$, defined for $C > 0$, be concave and twice continuously differentiable with $U' > 0$, $U'' < 0$ and constant elasticity of intertemporal substitution $-U'(C)/(C\,U''(C)) = 1/\eta > 0$. A path with positive consumption on $[0, \infty)$ has welfare $W = \int_0^\infty e^{-\bar\rho t} U(C(t))\, dt$ when this integrand is integrable on $[0, \infty)$. A contingent plan gives a feasible path for each tipping date $T > 0$ and a feasible path without a tip, such that the paths for any two dates $T_1, T_2$ agree for $0 \le t < \min(T_1, T_2)$ and the path for $T$ agrees with the path without a tip for $0 \le t < T$. With $P$ the carbon path without a tip, $W(T)$ the welfare of the path for $T$ and $W_{\mathrm{never}}$ the welfare of the path without a tip, the plan has expected welfare

$EW = \int_0^\infty W(T)\, f_P(T)\, dT + \Big(1 - \int_0^\infty f_P(T)\, dT\Big) W_{\mathrm{never}}$

when $H(P(\cdot))$ is integrable on every $[0, t]$ and $f_P$ and $W f_P$ are integrable on $(0, \infty)$. An optimal plan is a plan that has an expected welfare at least the expected welfare of every plan that has one.

## Sources

- F. van der Ploeg and A. de Zeeuw, "Climate tipping and economic growth: precautionary capital and the price of carbon", *Journal of the European Economic Association* 16(5):1577–1617, 2018, <https://doi.org/10.1093/jeea/jvx036>; author's accepted manuscript (Oxford repository, labelled accepted manuscript, third revision June 2017), read from page images: Section 2, equations (1)–(4) and footnote 9, and the definition of the social cost of carbon in Section 3.
