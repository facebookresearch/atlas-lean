# Stationary distributions of stochastic May–Leonard models

**Mean-field model.** Three competing species with counts $N_1, N_2, N_3$, system size $\Omega > 0$ and cyclic competition coefficients $\alpha, \beta \ge 0$ (indices mod $3$) follow

$$\frac{dN_i}{dt} = N_i\Big(r - \frac{N_i}{\Omega} - \frac{\alpha}{\Omega} N_{i+1} - \frac{\beta}{\Omega} N_{i+2}\Big).$$

Demographic noise is introduced by a stochastic mass-action reaction network on $\mathbb Z_{\ge 0}^3$ with reactions, for each $i$,

$$A_i \xrightarrow{b} 2A_i, \qquad 2A_i \xrightarrow{2/\Omega} A_i, \qquad A_i + A_{i+1} \xrightarrow{\alpha/\Omega} A_{i+1}, \qquad A_i + A_{i+2} \xrightarrow{\beta/\Omega} A_{i+2},$$

plus, in the **general variance model**, individual death $A_i \xrightarrow{d} \emptyset$ with $b - d = r > 0$. The **minimal model** has no individual death and $b = r$. For every death rate $d$, both have the displayed equations as their mean-field equations, their deterministic mass-action equations. The homocidal reaction $2A_i \to A_i$ fires with the mass-action propensity $\tfrac{2}{\Omega} \cdot \tfrac{N_i (N_i - 1)}{2} = N_i (N_i - 1)/\Omega$. A stationary distribution is a probability law $p$ on $\mathbb Z_{\ge 0}^3$ that solves $dp/dt = 0$ in the master equation of the chain.

**Proposition 1 (total extinction).** In the general variance model with $d > 0$, the unique stationary distribution is $\pi = \delta_{(0,0,0)}$. From every initial state, the chain almost surely reaches $(0,0,0)$ at a finite time and stays there: all three species go extinct with probability one.

**Proposition 2 (single-species persistence).** If $\alpha + \beta > 0$, the stationary distributions of the minimal model are exactly the convex combinations of four distinct laws, $\delta_{(0,0,0)}$ and, for each $i \in \{1,2,3\}$,

$$\pi(N) = \frac{(r\Omega)^{N_i}}{N_i!\,\big(e^{r\Omega} - 1\big)}\ \delta(N_{i+1})\,\delta(N_{i+2}), \qquad N_i \ge 1,$$

and these four are exactly its extremal stationary distributions. On the axis of species $i$, the $i$-th of these laws is the zero-truncated Poisson law of parameter $r\Omega$, the Poisson law $\mathrm{Po}(r\Omega)$ conditioned on $N_i \ge 1$, the other species being extinct.

## Remarks

**The source's version.** Barendregt and Thomas state: "Let $N=(N_1,N_2,N_3)$ be the vector of individuals in each population of the GV model. If the per capita death rate $d>0$, then the unique stationary distribution of the reaction system Eqs. (6–10) is $\pi(N)=\delta(N)$" (Proposition 1), and "Let $N=(N_1,N_2,N_3)$ be the population vector of the minimal model Eqs. (11–14). The reaction system Eqs. (11–14) has four distinct stationary distributions. Three may be expressed as component-wise stationary distributions of the form $\pi(N_i)=\frac{(r\Omega)^{N_i}}{N_i!\,(e^{r\Omega}-1)}\delta(N_{i+1})\delta(N_{i+2})$, (15) for $i\in\{1,2,3\}$, $N_i\ge 1$, with $\delta(x)$ being the distribution with unit probability at $x=0$, and with index addition taken cyclically on $\{1,2,3\}$. The fourth is $\pi(N)=\delta(N)$" (Proposition 2). Of the mean-field equations they say that "if $b-d=r$ from Eq. (3), the GV and minimal models are equivalent at the level of mean-field equations" (Section 2, after Eq. (4)).

Barendregt and Thomas take $\alpha, \beta \ge 0$ (Introduction, after Eq. (1); Appendix B). They state Proposition 2 without the condition $\alpha + \beta > 0$: the minimal model "has four distinct stationary distributions" (Proposition 2), and "the four stationary distributions described in Proposition 2 are the only possible stationary distributions for the system" (Appendix C, Remark). This fails at $\alpha = \beta = 0$, and, read literally, for every $\alpha, \beta$, since convex combinations of stationary distributions are stationary; see the Expansion.

They read Proposition 1 as total extinction "in the long-time limit, independent of initial conditions, with probability one" (the paragraph after Proposition 1). They recall that the mean-field model, for $\alpha + \beta > 2$ with $\alpha < 1$ or $\beta < 1$, "undergoes heteroclinic cycling", after May and Leonard (1975) (Introduction, after Eq. (1)).

In their simulations (Fig. 2, with $\alpha = 0.8$, $\beta = 1.3$, $r = 1$ and $\Omega = 30$), "In both cases two population extinctions occur quickly (Fig. 2c, d), but in the minimal model the third population does not go extinct (Fig. 2f)" (Section 3.2), and, comparing Propositions 1 and 2, that "two stochastic models both consistent with the same mean-field deterministic model can have fundamentally different long-term behavior" (Section 3.2, after Fig. 3).

## Expansion

With individual deaths, the origin is absorbing and reachable from every state, so every other state is transient and all stationary mass sits at extinction even though the deterministic model never reaches it; this mirrors the classical contrast between mean-field equilibria and stochastic extinction. Without individual deaths, a lone species can only lose individuals by pairwise homocidal competition, which needs two individuals, so the state with one survivor and zero for the others is a closed class that never reaches $0$. On that one-dimensional class the birth rate $rN$ and death rate $N(N-1)/\Omega$ satisfy detailed balance $\pi(N+1)/\pi(N) = r\Omega/(N+1)$, which yields the truncated Poisson law; equivalently it is the complex-balanced product-form distribution of Anderson and Kurtz restricted to the closed class.

Derived here, not stated in the source: at $\alpha = \beta = 0$ the three species evolve as independent birth–death chains, each with birth rate $rN$ and death rate $N(N-1)/\Omega$, whose law $\tau(N) = (r\Omega)^N/\big(N!\,(e^{r\Omega} - 1)\big)$, $N \ge 1$, is stationary; so the product $\pi(N) = \tau(N_1)\,\tau(N_2)\,\delta(N_3)$ is a stationary distribution of the minimal model. It charges the state $(1, 1, 0)$, where the four laws of Proposition 2 and all their convex combinations vanish, so the minimal model then has more than four extremal stationary distributions. The stationary distributions form a convex set, the master equation being linear; for $\alpha + \beta > 0$ the source's four distinct stationary distributions are its four extreme points.

## Sources

- N. W. Barendregt, P. J. Thomas, "Heteroclinic cycling and extinction in May-Leonard models with demographic stochasticity", Journal of Mathematical Biology 86(2) (2023) 30, Introduction (Eq. (1) and the paragraph after it), Section 2 (the paragraph after Eq. (4)), Equations (3)-(15), Propositions 1-2 and the paragraph after Proposition 1, Section 3.2 (Fig. 2 and the comparison after Fig. 3), Appendix A (Eq. (A5)), and the proofs in Appendices B-C (the master equation (B1) and the Remark after the proof of Proposition 2), <https://doi.org/10.1007/s00285-022-01859-4>, PMCID PMC9839821.
- R. M. May, W. J. Leonard, "Nonlinear aspects of competition between three species", SIAM Journal on Applied Mathematics 29(2) (1975) 243–253, <https://doi.org/10.1137/0129022>.
