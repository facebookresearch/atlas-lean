# Well-posedness of the nonlocal age-structured SIR model with age- or time-targeted vaccination

**Model.** Densities $S(t,a)$, $I(t,a)$, $R(t,a)$ of susceptible, infected and removed (recovered or immune) individuals of age $a \ge 0$ at time $t \in \mathbb I = [0,T]$, with $T>0$, satisfy the McKendrick-type system with nonlocal age-dependent transmission

$$\partial_t S + \partial_a S = -d_S S - S\int_0^\infty \lambda(a,a')\,I(t,a')\,da', \qquad \partial_t I + \partial_a I = -d_I I + S\int_0^\infty \lambda(a,a')\,I(t,a')\,da' - r_I I, \qquad \partial_t R + \partial_a R = -d_R R + r_I I,$$

with initial age profiles and birth boundary data at $a = 0$. Vaccination enters not as a source term but through jump conditions:

- **age-targeted policy:** at prescribed ages $\bar a_1 < \dots < \bar a_N$ a fraction $\eta_j(t) \in [0,1]$ of susceptibles is vaccinated, $S(t,\bar a_j+) = (1-\eta_j(t))S(t,\bar a_j-)$, $I(t, \bar a_j+) = I(t, \bar a_j-)$, $R(t,\bar a_j+) = R(t,\bar a_j-) + \eta_j(t)S(t,\bar a_j-)$;
- **time-targeted policy:** at campaign times $\bar t_1 < \dots < \bar t_N$ a fraction $\nu_k(a) \in [0,1]$ of susceptibles of each age is vaccinated, $S(\bar t_k+, a) = (1-\nu_k(a))S(\bar t_k-, a)$, $I$ unchanged, and $R$ gains $\nu_k(a) S(\bar t_k-,a)$.

Assume the source's hypotheses (λ) and (dr): $\lambda$ is continuous and Lipschitz in the age of the susceptible with $\|\lambda\|_{L^\infty} + \mathrm{TV}\big(\lambda(\cdot,a');\mathbb R^+\big) \le \Lambda_\infty$ for every $a' \ge 0$ (the source's (2.2)); each rate $\varphi = d_S, d_I, d_R, r_I$ is a Carathéodory function, Lipschitz in age, with $\|\varphi\|_{L^\infty} + \mathrm{TV}\big(\varphi(t,\cdot);\mathbb R^+\big) \le R_\infty$ for every $t \in \mathbb I$ (2.4) and $\|\varphi\|_{C^0(\mathbb I;L^1(\mathbb R^+;\mathbb R))} \le R_1$ (2.6). In particular every rate is integrable in age, so a constant positive death rate is excluded. The initial and boundary data are nonnegative and integrable with bounded variation (IB). Assume moreover $\lambda \ge 0$ and $d_S, d_I, d_R, r_I \ge 0$.

**Theorem.**

1. (Age-targeted policy.) For all vaccination ages $0 < \bar a_1 < \dots < \bar a_N$ and every control $\eta \in \mathrm{BV}(\mathbb I; [0,1]^N)$, the problem has a unique solution $(S, I, R) \in C^{0,1}\big(\mathbb I; L^1(\mathbb R^+; \mathbb R^3)\big)$ with $S, I, R \ge 0$.
2. (Time-targeted policy.) For all campaign times $0 < \bar t_1 < \dots < \bar t_N \le T$ and every control $\nu \in \mathrm{BV}(\mathbb R^+; [0,1]^N)$, a function of age, the problem has a unique solution with $S, I, R \ge 0$; on each interval $[\bar t_k, \bar t_{k+1})$, $0 \le k < N$, with $\bar t_0 = 0$, and on $[\bar t_N, T]$, it is Lipschitz continuous in time with values in $L^1(\mathbb R^+; \mathbb R^3)$, starting at $\bar t_k$ from the values the jump conditions give.

In both cases the solution depends Lipschitz continuously on the initial datum in $L^1$ and on the control in $L^\infty$, with a Lipschitz constant uniform over initial data bounded in $L^1$ and in total variation and controls bounded in total variation.

## Remarks

The source's Theorems 2.1 and 2.2 state the result under (λ) and (dr) alone, which put no sign on $\lambda$ or on the rates. Their proofs (§4.4) apply Theorem 3.1, which gives a solution only on some interval $[0, t_*]$ (Remark 3.2 shows that its assumptions allow blow-up in finite time), and reach all of $\mathbb I$, with nonnegative values, through Corollary 3.3. Its condition (NEG) holds for this model when $d_S, d_I, d_R \ge 0$, since the balance terms add up to $-d_S S - d_I I - d_R R$ (derived). The sign clause fails without $\lambda \ge 0$ and $r_I \ge 0$ (derived): with $\lambda = -1$, all rates $0$, $S_o = \mathbf 1_{[0,1]}$, $I_o = \mathbf 1_{[2,3]}$, $R_o = 0$ and zero boundary data, the infection term $S\int\lambda I$ is negative along characteristics from ages in $(0,1)$, so $I < 0$ for small $t$; $r_I < 0$ can likewise make $R$ negative. The statement therefore assumes $\lambda \ge 0$ and $d_S, d_I, d_R, r_I \ge 0$ for the whole theorem.

For the time-targeted policy, the source's Theorem 2.2 states a solution "as in (2.8)", that is in $C^{0,1}(\mathbb I; L^1(\mathbb R^+; \mathbb R^3))$. That fails as soon as a campaign vaccinates anyone (derived): the jump condition (1.5) gives $\|S(\bar t_k+) - S(\bar t_k-)\|_{L^1} = \int_0^\infty \nu_k(a)\,S(\bar t_k-, a)\,da$, which is positive unless $\nu_k S(\bar t_k-) = 0$ almost everywhere, so $t \mapsto S(t)$ is not continuous in $L^1$. The proof of Theorem 2.2 (§4.4) applies Theorem 3.1 on each interval $[\bar t_k, \bar t_{k+1}]$ with the initial data (4.62) at $\bar t_k$, which gives the regularity stated above. The source writes the control as $\nu \in \mathrm{BV}(\mathbb I; [0,1]^N)$, but each $\nu_k$ is a function of age in (1.5) and multiplies the initial datum at $\bar t_k$ in (4.62); the statement takes $\nu \in \mathrm{BV}(\mathbb R^+; [0,1]^N)$.

The Lipschitz constant of the source's stability estimate (Theorem 3.1, (3.14)) depends on the $L^1$ norm and the total variation of the initial datum and on the parameters of the problem, among them the bounds that the control's total variation gives on the boundary or initial data, which is why the dependence is stated on bounded sets.

For fixed campaign ages or times, continuous functionals of the state and control in the stated norms are continuous in the control on these bounded sets.

## Expansion

Both policies are special cases of a general initial–boundary value problem for $n$ coupled transport equations $\partial_t u_i + \partial_x(g_i u_i) = (\alpha_i[u] + \gamma_i)\cdot u$ on $\mathbb R^+$, with nonlocal Lipschitz coupling $\alpha_i$ and boundary/interface conditions given by Lipschitz functions of traces. For that problem, under the full hypotheses of the source's Theorem 3.1, including its bounds on the velocities and on the data, local existence and uniqueness of $L^1$ solutions with $\mathrm{BV}$ bounds follow from a fixed point on characteristics with Grönwall-type stability estimates; a positivity corollary holds when the data and boundary maps are nonnegative, the total source is nonpositive, and each source component is nonnegative where that state component vanishes and the others are nonnegative. The vaccination jumps are interface conditions at the ages $\bar a_j$, or restarts at the times $\bar t_k$, which conserve $S + I + R$ and preserve nonnegativity because $\eta_j, \nu_k \in [0,1]$.

## Sources

- Rinaldo M. Colombo, Mauro Garavello, "Well Posedness and Control in a NonLocal SIR Model", arXiv:1910.07389v1 (2019). Section 1 (the model (1.1) and the vaccination conditions (1.2) and (1.5)), Section 2 (the data (2.1), hypotheses (λ), (dr) and (IB), Theorems 2.1 and 2.2), Section 3 (Theorem 3.1, Remark 3.2, Corollary 3.3), §4.3 (proof of Corollary 3.3) and §4.4 (proofs of Theorems 2.1 and 2.2, (4.58)–(4.62)). <https://doi.org/10.48550/arXiv.1910.07389>. Published version: Applied Mathematics & Optimization 84(1) (2021), 737–771, <https://doi.org/10.1007/s00245-020-09660-9>; locators above refer to the arXiv version.
