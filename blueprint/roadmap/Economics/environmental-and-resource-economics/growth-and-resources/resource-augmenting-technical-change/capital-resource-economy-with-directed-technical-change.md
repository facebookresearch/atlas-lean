# Capital–resource economy with directed technical change

In the model of Di Maria and Valente, final output is a CES aggregate of a capital-intensive good $\tilde K$ and a resource-intensive good $\tilde R$,

$$
Y = \Big(\gamma \tilde K^{\frac{\sigma-1}{\sigma}} + (1-\gamma) \tilde R^{\frac{\sigma-1}{\sigma}}\Big)^{\frac{\sigma}{\sigma-1}}, \qquad \gamma \in (0,1),\ 0 < \sigma < 1.
$$

All paths are real-valued extensions of paths on nonnegative time $t \ge 0$. The model is stated on an interior path: $K, R, n, m, \tilde K, \tilde R, r, q$ are strictly positive at every nonnegative time, and $H$ is nonnegative. Time derivatives are taken within $[0,\infty)$, including the right derivative at zero.

These goods are produced competitively from $n$ capital-specific and $m$ resource-specific intermediate varieties, $\tilde K = \big(\int_0^n (y^K_j)^\beta dj\big)^{1/\beta}$ and $\tilde R = \big(\int_0^m (y^R_j)^\beta dj\big)^{1/\beta}$ with $\beta \in (0,1)$. Each variety is supplied by a patent-holding monopolist with a linear technology using one unit of capital $K$ (rental rate $r$) or of extracted resource $R$ (price $q$) per unit, so monopoly prices are $r/\beta$ and $q/\beta$. Extraction is costless from a finite stock $H$ with $\dot H = -R$ and $\int_0^\infty R\,dt \le H(0)$, and extracting firms maximize $\int_0^\infty q R\, e^{-\int_0^t r}\,dt$. Output is the numeraire, and the numbers of varieties $n$, $m$ are paths in time.

Patent monopolies are represented by indexed output, input and monopoly-price schedules. Variety outputs are nonnegative on $j \in [0, n(t)]$ or $j \in [0, m(t)]$, respectively, and the corresponding input schedules satisfy $k_j = y^K_j$ and $a_j = y^R_j$. Input markets clear: $\int_0^{n(t)} k_j\,dj = K(t)$ and $\int_0^{m(t)} a_j\,dj = R(t)$. Every displayed variety and input-market integral is interval-integrable. Infinite-horizon integrals are Lebesgue integrals on $(0,\infty)$, and $r$ is interval-integrable on every $[0,t]$. The extraction admissible set consists of nonnegative paths $A$ with integrable extraction, $\int_0^\infty A\,dt \le H(0)$, and integrable discounted revenue of finite real value. The chosen extraction path $R$ belongs to this set and attains its greatest discounted revenue.

With $N = n^{(1-\beta)/\beta}$ and $M = m^{(1-\beta)/\beta}$, the production side of a competitive equilibrium satisfies

$$
Y = \Big(\gamma (NK)^{\frac{\sigma-1}{\sigma}} + (1-\gamma)(MR)^{\frac{\sigma-1}{\sigma}}\Big)^{\frac{\sigma}{\sigma-1}}, \qquad r = \beta N f_x(x), \qquad q = \beta M (1-\gamma) f(x)^{1/\sigma}, \qquad \frac{\dot q}{q} = r,
$$

where $x = NK/(MR)$ is the *augmented capital–resource ratio* and

$$
f(x) = Y/(MR) = \big(\gamma x^{\frac{\sigma-1}{\sigma}} + 1 - \gamma\big)^{\frac{\sigma}{\sigma-1}}.
$$

The function $f$ is differentiable at each attained ratio $x(t)$, and $q$, $N$, $M$ are differentiable within nonnegative time at every $t \ge 0$. Let $E$ be the production-side predicate defined by these equations and the model conditions above. A supplied predicate $C$ gives the remaining competitive-equilibrium conditions, including any household and research conditions not specified on this page. Full competitive equilibrium is represented by $E \land C$. An additional family of paths lists every further endogenous level used by $C$.

The last condition is the Hotelling rule. The rates $\dot N/N$ and $\dot M/M$ are the rates of capital-augmenting and resource-augmenting technical progress. A *balanced growth equilibrium* is a competitive equilibrium in which all endogenous variables grow at finite constant rates. Here the endogenous levels comprise $Y, K, R, H, n, m, \tilde K, \tilde R, r, q$, the output price, $N, M, x, f(x)$, each variety's output, input and price, and every additional level listed for $C$. For each level $z$, finite constant proportional growth means that a real constant $g_z$ satisfies $z(t) \ne 0$ and $\dot z(t) = g_z z(t)$. Aggregate and additional levels satisfy this condition for every $t \ge 0$; the output, input and price of a variety $j \ge 0$ satisfy it at its active times, the $t \ge 0$ with $j \le n(t)$ for a capital variety or $j \le m(t)$ for a resource variety, with constants allowed to depend on the variety. Derived growth rates are rates rather than additional endogenous levels.

## Sources

- C. Di Maria and S. Valente, "Hicks meets Hotelling: the direction of technical change in capital–resource economies", *Environment and Development Economics* 13(6):691–717, 2008, <https://doi.org/10.1017/S1355770X08004567>; published version (institutional repository, labelled published version): Section 3, equations (3)–(20), and the definition of a balanced growth equilibrium before Proposition 1, printed p. 701.
