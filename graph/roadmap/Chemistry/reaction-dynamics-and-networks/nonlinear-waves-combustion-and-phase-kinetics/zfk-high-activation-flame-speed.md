# Zeldovich–Frank-Kamenetskii High-Activation-Energy Flame Speed

Adiabatic premixed flames with unit Lewis number have a unique traveling wave, and as the Zeldovich number tends to infinity the rescaled flame speed converges to the Zeldovich–Frank-Kamenetskii value.

For an adiabatic premixed flame with unit Lewis number, the reduced temperature $\theta \in [0,1]$ and fuel mass fraction $Y$ of a traveling wave satisfy $Y = 1-\theta$, so the wave reduces to the scalar problem

$$
\theta'' + c\,\theta' + f(\theta) = 0 \ \text{on}\ \mathbb{R}, \qquad \theta(-\infty)=1, \qquad \theta(+\infty)=0,
$$

with burnt gas at $\xi \to -\infty$, fresh gas at $\xi \to +\infty$, and wave speed $c>0$.

(i) Existence and uniqueness. Let $f$ be Lipschitz on $[0,1]$ of ignition type: there is $\theta_i \in (0,1)$ with $f=0$ on $[0,\theta_i]$, $f>0$ on $(\theta_i,1)$, and $f(1)=0$. Then there is exactly one $c>0$ for which a solution exists, and the solution is unique up to translation and strictly decreasing.

(ii) Singular limit. Fix $\Lambda>0$, a heat-release parameter $\sigma \in (0,1)$, and a Lipschitz cutoff $\chi:[0,1]\to[0,1]$ with $\chi=0$ on $[0,\theta_i]$ and $\chi=1$ on $[\theta_i',1]$ for some $\theta_i<\theta_i'<1$. For the Zeldovich number $\beta>0$ define the Arrhenius rate

$$
f_\beta(\theta) = \Lambda\,(1-\theta)\, \exp\!\left( -\frac{\beta(1-\theta)}{1-\sigma(1-\theta)} \right) \chi(\theta),
$$

and let $c_\beta$ be the unique speed from (i). Then

$$
\lim_{\beta\to\infty} \beta^2 c_\beta^2 = 2\Lambda .
$$

Equivalently, $\beta^2 f_\beta$ concentrates at $\theta=1$ with $\int_0^1 \beta^2 f_\beta \to \Lambda$, and the speed of the rescaled problem tends to $\sqrt{2\Lambda}$, the speed of the flame-sheet (delta-function reaction) limit.

In dimensional variables, with $\beta = E(T_b-T_u)/(RT_b^2)$ and $\Lambda$ proportional to $A\,e^{-E/(RT_b)}$, this is the classical formula $S_L^2 \propto (2\lambda A/(\rho_u c_p))\,\beta^{-2} e^{-E/(RT_b)}$, up to the stoichiometric and Lewis-number factors fixed by the nondimensionalization.

## Context

The ZFK formula is the foundational result of laminar flame theory: it explains the strong exponential dependence of flame speed on the burnt-gas temperature and justifies replacing the reaction zone by a thin sheet. The cutoff $\chi$ resolves the cold-boundary difficulty, since a pure Arrhenius rate is positive in the fresh gas.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is a phase-plane argument: in the $(\theta,\theta')$ plane the fresh state $(0,0)$ is a line of rest points for $\theta \le \theta_i$, so the wave is the unique orbit joining the unstable manifold of $(1,0)$ to the point $(\theta_i, -c\theta_i)$, and strict monotonicity of the arrival point in $c$ gives a unique speed. For (ii) one rescales $\xi$ by $\beta$, so the reaction term becomes $\beta^2 f_\beta$, and proves uniform a priori bounds on the rescaled speeds. In the thin reaction zone $\theta'' + \beta^2 f_\beta(\theta) \approx 0$, so the energy integral gives $\tfrac12\theta'^2 = \int_\theta^1 \beta^2 f_\beta$, while in the preheat zone $\theta' = -c\theta$; matching yields $c^2 = 2\int_0^1 \beta^2 f_\beta$ in the limit. Prerequisites are the shooting lemma for ignition-type nonlinearities, compactness of traveling waves under weak-star convergence of the reaction measure, and the elementary asymptotics $\int_0^{s_0} s\,e^{-\beta s/(1-\sigma s)}\,ds = \beta^{-2}(1+O(\beta^{-1}))$.

## Sources

- [H. Berestycki, B. Nicolaenko and B. Scheurer, Traveling wave solutions to combustion models and their singular limits, SIAM J. Math. Anal. 16 (1985) 1207–1242](https://doi.org/10.1137/0516088)
