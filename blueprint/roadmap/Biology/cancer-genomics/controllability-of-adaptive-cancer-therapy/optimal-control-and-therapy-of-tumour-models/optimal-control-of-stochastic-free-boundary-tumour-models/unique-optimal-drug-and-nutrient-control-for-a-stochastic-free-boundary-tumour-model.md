# Unique optimal drug and nutrient control for a stochastic free-boundary tumour model

**Setting.** A radially symmetric tumour occupies $\{|x|<R(t)\}\subset\mathbb{R}^3$ and contains proliferating, quiescent and dead cells with densities $P,Q,D$, $P+Q+D=N$, moving with a radial velocity field $v$; nutrient $C$ and drug $W$ diffuse and are consumed. In the deterministic model, $C_t=D_1\Delta C-(K_1(C)P+K_2(C)Q)$ and $W_t=D_2\Delta W-(K_3(W)P+K_4(W)Q)$ with boundary values $\bar C(t),\bar W(t)$ on $|x|=R(t)$; $P,Q,D$ obey transport equations $\partial_t P+\mathrm{div}(Pv)=[K_B-K_Q-K_A-G_1(W)]P+K_PQ$ and analogous equations for $Q,D$ with rates depending on $C$ (proliferation, quiescence, apoptosis, recruitment, necrosis) and drug kill rates $G_1,G_2$; summing gives $\mathrm{div}\,v=(K_BP-K_RD)/N$ and $R'(t)=v(R(t),t)$. After the change of variables $\rho=|x|/R(t)$, $\eta=R$, the stochastic model adds multiplicative noise to every equation, e.g.

$$dc=\Big[D_1\rho^{-2}\partial_\rho(\rho^2\partial_\rho c)+u(1,\tau)\rho\,\partial_\rho c-\eta^2f(c,p,q)\Big]d\tau+c\sum_{i=0}^m h^1_i(\rho)\,dB_i,$$

with an $m$-dimensional Brownian motion $B$ and similar terms for $w,p,q,a,\eta$. The controls are an interior nutrient source $u_1$ and drug source $u_2$, added to the drifts of the $c$ and $w$ equations, and boundary supplies $\bar c,\bar w$, entering through $c(1,\tau)=c_1(\tau)+\bar c(\tau)$ and $w(1,\tau)=w_1(\tau)+\bar w(\tau)$, where $c_1,w_1$ are the given boundary values. For almost every sample path they range over the admissible sets ((53)–(56) in the arXiv numbering of the source)

$$C_{ad}=\{v\in C([0,1]\times[0,T]):\ l_1^*\le v\le l_1^{**}\},\qquad W_{ad}=\{v\in C([0,1]\times[0,T]):\ l_2^*\le v\le l_2^{**}\},$$

$$C^1_{ad}=\{v\in C[0,T]:\ v'\in L^p[0,T],\ v(0)=0,\ l_3^*\le v\le l_3^{**}\},\qquad W^1_{ad}=\{v\in C[0,T]:\ v'\in L^p[0,T],\ v(0)=0,\ l_4^*\le v\le l_4^{**}\},$$

with a fixed $p>5$ and $(u_1,u_2,\bar c,\bar w)\in C_{ad}\times W_{ad}\times C^1_{ad}\times W^1_{ad}$, where $r_1^*,r_2^*,l_1^*,l_1^{**},l_2^*,l_2^{**}\in C^{2+\alpha,1+\alpha/2}([0,1]\times[0,T])$, $r_3^*,r_4^*,l_3^*,l_3^{**},l_4^*,l_4^{**}\in C^{1+\alpha/2}[0,T]$ and $l_3^*(0)=l_3^{**}(0)=l_4^*(0)=l_4^{**}(0)=0$. The cost is

$$J=\int_0^1\!\!\int_0^T\rho^2\big(\lambda_1p^2+\lambda_2q^2+(u_1-r_1^*)^2+(u_2-r_2^*)^2\big)\,d\tau\,d\rho+\int_0^T\big((\bar c-r_3^*)^2+(\bar w-r_4^*)^2\big)d\tau.$$

**Assumptions** (Assumption 3.1 of the source). A. The rates $K_1(c)$, $K_2(c)$, $K_3(w)$, $K_4(w)$, $K_A(c)$, $K_B(c)$, $K_D(c)$, $K_P(c)$, $K_Q(c)$, $G_1(w)$, $G_2(w)$ are $C^2$. B. The initial data $p_0,q_0,a_0$ are non-negative $C^1$ functions. C. On the parabolic boundary $\partial Q^1_T\setminus(B\times\{t=T\})$ of $Q^1_T=\{(x,\tau)\in\mathbb R^3\times\mathbb R:|x|<1,\ 0<\tau\le T\}$, where $B$ is the closed unit ball, $c(|x|,\tau)$ and $w(|x|,\tau)$ are non-negative and equal to given functions $\Psi,\Psi_1\in C^{2+\alpha,1+\alpha/2}(Q^1_T)$ for some $0<\alpha<1$. D. The noise coefficients $h^j_i$ ($i=0,\dots,m$, $j=1,\dots,5$) are $C^2$ with $\partial_\rho h^j_i(0)=h^j_i(1)=0$. The initial data satisfy (30): $0\le c_0\le c_1(0)$, $0\le w_0\le w_1(0)$, $c_0'(0)=w_0'(0)=0$, $c_0(1)=c_1(0)$, $w_0(1)=w_1(0)$, and $p_0,q_0,a_0\ge0$ with $p_0+q_0+a_0=N$.

**Theorem.** Under Assumption 3.1 and (30):

1. For almost every sample path the stochastic system has a unique solution for every $T>0$, with $\eta\in C[0,T]$, $c,w$ continuous on the unit ball cylinder and $p,q,a$ continuous on $[0,1]\times[0,T]$, all adapted to the Brownian filtration; the solution map is Lipschitz in the controls.
2. The stochastic adjoint system has a unique adapted solution, Lipschitz in the controls.
3. There is $T>0$ such that the stochastic optimal control problem has a unique optimal control, adapted to the filtration, characterized by the projection formulas

$$u_1^*=\mathcal{F}_1(-z_c+r_1^*),\quad u_2^*=\mathcal{F}_2(-z_w+r_2^*),\quad \bar c^*=\mathcal{F}_3\big(D_1\partial_\rho z_c(1,\cdot)+r_3^*\big),\quad \bar w^*=\mathcal{F}_4\big(D_2\partial_\rho z_w(1,\cdot)+r_4^*\big),$$

where $\mathcal{F}_i$ clips its argument to $[l_i^*,l_i^{**}]$ and $z_c,z_w$ are the first two components of the solution $(z_c,z_w,z_p,z_q,z_a,z_\eta)$ of the linear backward stochastic adjoint system ((70)–(82) in the arXiv numbering), whose $c$- and $w$-equations read

$$dz_c=\Big[-D_1\rho^{-2}\partial_\rho(\rho^2\partial_\rho z_c)+u^*(1,\tau)\rho\,\partial_\rho z_c+3u^*(1,\tau)z_c+z_c\sum_{i=0}^m(h^1_i)^2-f^*\Big]d\tau-z_c\sum_{i=0}^mh^1_i\,dB_i,$$

$$dz_w=\Big[-D_2\rho^{-2}\partial_\rho(\rho^2\partial_\rho z_w)+u^*(1,\tau)\rho\,\partial_\rho z_w+3u^*(1,\tau)z_w+z_w\sum_{i=0}^m(h^2_i)^2-g^*\Big]d\tau-z_w\sum_{i=0}^mh^2_i\,dB_i,$$

with $\partial_\rho z_c(0,\tau)=z_c(1,\tau)=0$, $\partial_\rho z_w(0,\tau)=z_w(1,\tau)=0$ and $z_c(\rho,T)=z_w(\rho,T)=0$. Here $u^*$ is the radial velocity of the optimal state, and $f^*,g^*$ are the explicit linear combinations of $z_c,z_w,z_p,z_q,z_a,z_\eta$ given in the source, with coefficients built from the partial derivatives in $c$ (resp. $w$) of the reaction terms along the optimal state; the remaining components solve transport equations ((76)–(81)) and a scalar equation for $z_\eta$ ((82)), all with zero terminal data. The stochastic optimal control also minimizes the expected cost, and the deterministic expected-cost problem has a unique optimal control; analogous results hold with correlated Brownian motions.

## Expansion

The key device is a pathwise change of variables: multiplying each unknown by an exponential of the noise, $c=e^{\sum_i h^1_iB_i-\frac12(\cdot)\tau}\tilde c$ and similarly for the others, turns the multiplicative-noise system into a random but deterministic-in-form PDE system for almost every $\omega$. Deterministic parabolic estimates (Hölder and $W^{2,1}_p$ theory for the nutrient and drug equations, characteristics for the transport equations) and a contraction argument then give pathwise well-posedness. For the control problem, Lipschitz dependence of states and adjoints on the controls with constants of order $T$ makes the optimality map a contraction for small $T$, giving existence and uniqueness, while Ekeland's variational principle yields the necessary conditions for an approximate minimizer that pass to the limit.

## Sources

- Sakine Esmaili, M. R. Eslahchi, Delfim F. M. Torres, "Optimal control for a nonlinear stochastic PDE model of cancer growth", arXiv:2307.09574 (2023): Section 2 (Ekeland's variational principle, function spaces, auxiliary existence lemmas), Section 3 (deterministic free-boundary tumour model, stochastic model, existence and uniqueness theorem), Section 4 (cost functional, Lipschitz estimates for states and adjoints, adjoint existence theorem, necessary conditions, existence and uniqueness of the stochastic optimal control, correlated-noise extension). <https://doi.org/10.48550/arXiv.2307.09574> Published version: Optimization 73 (2024), no. 9, 2745--2789, <https://doi.org/10.1080/02331934.2023.2232141>.
