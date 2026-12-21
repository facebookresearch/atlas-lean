# Global stability of an epidemic population game with disease deaths

**Strategic population.** A large population chooses among $n\ge 2$ strategies. Strategy $\ell$ yields transmission rate $\vec\beta_\ell$ and inherent cost $c_\ell$, ordered so that $\vec\beta_1<\dots<\vec\beta_n$ and $c_1>\dots>c_n$. Write $\tilde c_i = c_i - c_n$. The population state $x$ lies in the simplex $\mathbb X$, and the aggregate transmission rate is $\mathcal B = \vec\beta^{T}x$. Strategies evolve by an evolutionary dynamics model

$$
\dot x_i = \sum_{j\ne i} x_j\,\mathcal T_{ji}(x,p) - \sum_{j\ne i} x_i\,\mathcal T_{ij}(x,p),
$$

driven by a revision protocol $\mathcal T$ and payoff vector $p$, where the rates of $\mathcal T$ are nonnegative and bounded by a positive constant on $\mathbb X$, and $\mathcal T$ is Lipschitz on $\mathbb X\times\mathbb R^n$. Two assumptions on the protocol are used:

- *Nash stationarity*: $\dot x = 0$ iff $x$ is a best response to $p$.
- *$\delta$-passivity with homogeneity*: there are a storage function $\mathcal S(x,p)\ge 0$, which at each $(x,p)$ with $x\in\mathbb X$ has a derivative within $\mathbb X\times\mathbb R^n$, and a dissipation $\mathcal P(x,p)\ge 0$, with $\mathcal P$ Lipschitz on $\mathbb X\times\mathbb R^n$, both vanishing exactly at rest points, with $\partial_x\mathcal S\,\dot x + \partial_p\mathcal S\,u\le -\mathcal P + u^{T}\dot x$ for all $u$, and $\mathcal P(x,\alpha p)\ge\mathcal P(x,p)$ for $\alpha\ge 1$.

**Epidemic.** The infectious and recovered fractions follow the normalized SIRS model with disease mortality ([Lyapunov function for the normalized SIRS model with disease mortality](lyapunov-function-for-the-normalized-sirs-model-with-disease-mortality.md)) with transmission rate $\mathcal B(t)$: for a birth rate $\theta$, a natural death rate $\zeta$, a recovery rate $\gamma$, a waning-immunity rate $\psi$ and a disease death rate $\delta$, with $\sigma=\theta+\gamma+\delta$ and $\omega=\theta+\psi$, $\dot I=(\mathcal B(t)(1-I-R)+\delta I-\sigma)I$ and $\dot R=\gamma I-\omega R+\delta RI$. Assume $\theta\ge 0$, $0<\delta<\gamma$, $\delta<\omega$ and $\sigma<\vec\beta_1$. Also assume the marginal costs are increasing as transmission falls: $\frac{c_i - c_{i+1}}{\vec\beta_{i+1} - \vec\beta_i} > \frac{c_{i+1} - c_{i+2}}{\vec\beta_{i+2} - \vec\beta_{i+1}}$ for $n\ge 3$.

**Planner.** Fix a budget $c^*\in(0,\tilde c_1)\setminus\{\tilde c_n,\dots,\tilde c_1\}$. Let $x^* = \arg\min\{\vec\beta^{T}x : \tilde c^{T}x\le c^*,\ x\in\mathbb X\}$, which is unique, satisfies $\tilde c^{T}x^* = c^*$ and gives positive weight to exactly two adjacent strategies, and set $\beta^* = \vec\beta^{T}x^*$. Payoffs are $p = r - c$ with reward $r = q\vec\beta + r^*$, where the scalar incentive $q$ evolves as $\dot q = G(I,R,x,q)$ and $r^*$ is chosen per strategy ($r^*_i = \tilde c_i$, except $r^*_i<\tilde c_i$ for strategies unused by $x^*$ when $n>2$). The policy is $G = -\partial_{\mathcal B}\mathscr S$, where

$$
\mathscr S(I,R,\mathcal B) = \hat I_{\mathcal B}\ln\frac{\hat I_{\mathcal B}}{I} - (\hat I_{\mathcal B} - I) + \frac{a_{\mathcal B}}{2}(\hat R_{\mathcal B} - R)^2 + \frac{\upsilon^2}{2}(\mathcal B - \beta^*)^2,
$$

with $a_{\mathcal B} = \mathcal B/(\gamma + \delta\hat R_{\mathcal B})$, $(\hat I_{\mathcal B},\hat R_{\mathcal B})$ the endemic equilibrium at transmission rate $\mathcal B$, and a design gain $\upsilon>0$.

A forward trajectory of the coupled system solves its equations for $t\ge 0$, with the right derivative at $t=0$, and keeps $x(t)$ in $\mathbb X$.

**Theorem.** Under these assumptions, the equilibrium $e^* = (I^*,R^*,x^*,0)$, where $(I^*,R^*)=(\hat I_{\beta^*},\hat R_{\beta^*})$, of the coupled evolutionary-dynamics and epidemic system is globally asymptotically stable on $\mathbb Y = \{0<I\le 1,\ 0\le R\le 1-I\}\times\mathbb X\times\mathbb R$ in the following sense, for the Lyapunov function $\mathcal L=\mathscr S(I,R,\mathcal B)+\mathcal S(x,p)$: $e^*\in\mathbb Y$ is an equilibrium, $\mathcal L\ge 0$ on $\mathbb Y$ with $e^*$ its only zero there, a forward trajectory exists from every initial state in $\mathbb Y$, and every forward trajectory starting in $\mathbb Y$ stays in $\mathbb Y$ and has $e^*$ as its one and only accumulation point. Moreover $\hat I_{\beta^*}\le\hat I_{\vec\beta^{T}x}$ for every $x\in\mathbb X$ with $\tilde c^{T}x\le c^*$, and $(I,R,x,q,\mathcal B)(t)\to(I^*,R^*,x^*,0,\beta^*)$ and the planner's running cost $r(t)^{T}x(t)\to c^*$, as does its time average $\frac1t\int_0^t r(s)^{T}x(s)\,ds$.

## Remarks

The source's claims beyond the statement above. Every impartial pairwise comparison protocol with nondecreasing switching rates, such as Smith's protocol, satisfies Nash stationarity and $\delta$-passivity with homogeneity (Certório, Martins and La, 2022, Section II). Under the policy $G$, the endemic infection level converges to the lowest one achievable with long-run average cost $c^*$, without the planner knowing the protocol (Certório, Martins and La, 2022, Section IV).

## Sources

- Jair Certorio, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", IEEE Control Systems Letters 6 (2022), 3229–3234, <https://doi.org/10.1109/lcsys.2022.3183477>. Published version of arXiv:2204.00953, cited next; locators there refer to the arXiv version.
- Jair Certório, Nuno C. Martins, Richard J. La, "Epidemic Population Games With Nonnegligible Disease Death Rate", arXiv 2022: Section II (evolutionary dynamics model, Definition 1, Assumptions 1–2), Section III (Assumptions 3–4, Definition 2), Section IV (the stabilizing policy $G$, Definition 3, Theorem 1). The source does not prove that forward trajectories exist, or the minimality clause; those are derived here. <https://doi.org/10.48550/arXiv.2204.00953>
