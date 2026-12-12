# Merton problem with proportional transaction costs

On a complete filtered probability space with a complete, right-continuous filtration carrying a Brownian motion $W$ relative to that filtration, a bond has constant value $1$ and a stock has price $S_t = S_0\exp((\mu - \sigma^2/2)t + \sigma W_t)$ with $S_0, \sigma > 0$ and $\mu \in \mathbb R$. Brownian increments $W_t-W_s$ are independent of the filtration at $s$ whenever $0 \le s \le t$. Purchases cost a fraction $\bar\lambda \in [0, \infty)$ and sales a fraction $\underline\lambda \in [0, 1)$ of the amount transacted, not both zero, so the ask and bid prices are $\bar S = (1 + \bar\lambda)S$ and $\underline S = (1 - \underline\lambda)S$. The investor starts with $\eta_B \ge 0$ bonds and $\eta_S \ge 0$ shares.

Time ranges over $[0,\infty)$; $dt$ is Lebesgue measure pulled back along its inclusion in $\mathbb R$.

- A _trading strategy_ is a predictable process $\varphi = (\varphi^0, \varphi^1)$ of holdings in bond and stock, with finite variation on every compact time interval almost surely and no right-continuity requirement. Write $\varphi^1_t = \varphi^1_0 + \varphi^\uparrow_t - \varphi^\downarrow_t$, where the purchase and sale processes are predictable, increasing, and start at zero. They do not grow at the same time, expressed by the Jordan variation identity

    $$
    \operatorname{Var}_{[s,t]}(\varphi^1)
    =\varphi^\uparrow_t-\varphi^\uparrow_s
     +\varphi^\downarrow_t-\varphi^\downarrow_s
    \qquad (0\le s\le t).
    $$

    Each increasing process $u$ has a locally finite increment measure $\nu_u$ satisfying

    $$
    \nu_u([0,T))=u_{T-},\qquad
    \nu_u([0,T])=u_{T+}.
    $$

    At zero the left limit means the initial value. The measures may charge zero, and the actual path values at jump times are retained. A _consumption rate_ is a jointly measurable, nonnegative adapted $c$ that is integrable on every compact time interval almost surely.

- For a price path $p$ and an increasing trade process $u$, use the endpoint convention

    $$
    \mathcal I_T(p,u)
    =\int_{[0,T)}p_{t-}\,d\nu_u(t)
     +p_{T-}(u_T-u_{T-}).
    $$

    Thus time zero records the pre-trade endowment, an initial bulk trade enters every positive-time balance, and both left and right jumps are allowed. $(\varphi,c)$ is _self-financing_ for bid and ask prices $(\underline S,\bar S)$ if, simultaneously for all $T\ge0$ almost surely, the two price integrals are integrable and

    $$
    \varphi^0_T
    =\varphi^0_0+\mathcal I_T(\underline S,\varphi^\downarrow)
     -\mathcal I_T(\bar S,\varphi^\uparrow)
     -\int_{[0,T]}c_t\,dt.
    $$

    For a frictionless price $\tilde S$, the same condition with $\underline S=\bar S=\tilde S$ applies, using the same predictable finite-variation strategy class and endpoint convention.

- The _liquidation value_ is

    $$
    V(\varphi)
    =\varphi^0+(\varphi^1)^+\underline S-(\varphi^1)^-\bar S
    $$

    and in the frictionless market $\varphi^0+\varphi^1\tilde S$. A self-financing pair is _admissible_ if $(\varphi^0_0,\varphi^1_0)=(\eta_B,\eta_S)$ and its value is nonnegative at all times almost surely, and _optimal_ if it maximizes $E\int_0^\infty e^{-\delta t}\log c_t\,dt$ over admissible pairs, for a fixed $\delta>0$. Utility takes values in the extended reals, with $\log0=-\infty$. Its positive and negative parts are integrated separately over time and probability; if the expected negative part is infinite, utility is $-\infty$, including when both parts are infinite.

- A semimartingale $\tilde S$ is a _shadow price process_ if $\underline S\le\tilde S\le\bar S$ at all times almost surely and the supremum of expected utility over admissible pairs for the frictionless price $\tilde S$ equals that for $S$ with transaction costs. Here a semimartingale is an adapted càdlàg process with a decomposition $\tilde S=M+A$ simultaneously at all times almost surely, where $M$ is an adapted càdlàg local martingale and $A$ is adapted, càdlàg, and has finite variation on compact intervals. A local martingale has increasing stopping times $\tau_n$ tending to infinity almost surely such that each stopped process is an integrable martingale.

## Sources

- J. Kallsen and J. Muhle-Karbe, "On using shadow prices in portfolio optimization with transaction costs", *The Annals of Applied Probability* 20(4):1341–1358, 2010, <https://doi.org/10.1214/09-AAP648>, read from the IMS electronic reprint arXiv:1010.4989v1, which differs from the original only in pagination and typographic detail: Section 2, (2.1)–(2.5) and Definitions 2.1 and 2.3, with Remark 2.2 for the frictionless case; Section 3, Definition 3.1.
