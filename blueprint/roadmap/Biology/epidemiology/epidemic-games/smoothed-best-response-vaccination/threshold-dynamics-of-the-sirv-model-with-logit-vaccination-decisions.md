# Threshold dynamics of the SIRV model with logit vaccination decisions

**Model.** Susceptible, infected, recovered and vaccinated numbers satisfy

$$\dot S = A - \frac{\beta S I}{N^q} - dS - S\varphi, \quad \dot I = \frac{\beta S I}{N^q} - (r+d) I, \quad \dot R = rI - dR, \quad \dot V = S\varphi - dV,$$

with $N = S+I+R+V$, recruitment $A > 0$, death rate $d > 0$, transmission coefficient $\beta > 0$, recovery rate $r > 0$, and incidence exponent $q \in [0,1]$ ($q=0$ bilinear, $q=1$ standard incidence). Since $\dot N = A - dN$, the region $\Gamma = \{(S,I,R,V) \in \mathbb{R}^4_+ : N \le A/d\}$ is positively invariant and globally attracting. Immunity from recovery and vaccination is permanent.

**Smoothed best-response vaccination.** A susceptible facing the decision weighs the benefit $W_p = \beta I/N^q$ (the force of infection avoided) against a constant perceived cost $W_n = \alpha > 0$ and vaccinates with probability

$$s(W) = \frac{e^{kW_p}}{e^{kW_p} + e^{kW_n}} = \frac{1 + \tanh(kW/2)}{2}, \qquad W = W_p - W_n,$$

where $k \ge 0$ is the degree of rationality. The per-capita vaccination rate is $\varphi = \phi\, s(W)$ with $\phi \in (0,1)$ the fraction of susceptibles facing the decision per unit time. As $k \to \infty$, $s$ tends to the best response ($1$ if $W>0$, $0$ if $W<0$, any value in $[0,1]$ if $W=0$); $k = 0$ gives $s \equiv 1/2$.

**Disease-free equilibrium and $\mathcal{R}_0$.** At $I = 0$, $s = (1-\tanh(k\alpha/2))/2$, so the disease-free equilibrium is $E_0 = (S_0^*, 0, 0, V_0^*)$ with

$$S_0^* = \frac{2A}{2d + \phi\,(1-\tanh(k\alpha/2))}, \qquad V_0^* = \frac{\phi A\,(1-\tanh(k\alpha/2))}{d\,\bigl(2d + \phi\,(1-\tanh(k\alpha/2))\bigr)},$$

and the next-generation method gives

$$\mathcal{R}_0 = \frac{2\beta A}{(A/d)^q\,(r+d)\,\bigl(2d + \phi\,(1-\tanh(k\alpha/2))\bigr)} .$$

**Theorem 1.** If $\mathcal{R}_0 < 1$, $E_0$ is the only equilibrium in $\Gamma$ and it is locally asymptotically stable; if $\mathcal{R}_0 > 1$, $E_0$ is unstable.

**Theorem 2.** If $\mathcal{R}_0 > 1$, an endemic equilibrium $E_1 = (S_1^*, I_1^*, R_1^*, V_1^*)$ exists in $\Gamma$ and is locally asymptotically stable.

## Remarks

The source gives no sign for $\beta$ or $r$ in its model (Section 2); its Section 4 takes $\beta$ positive ("when $k$ and $\alpha$ are both positive (as well as $\phi$ and $\beta$)"), and its proof of Theorem 2 takes $S_1^* = (A/d)^q (r+d)/\beta > 0$ and $R_1^* > 0$, which presuppose $\beta > 0$ and $r > 0$; for some $\beta < 0$ or $r < 0$ the statement fails, see the Expansion.

For its best-response model, systems (18) and (19), the source notes (Section 4) that $\lim_{k \to \infty} \mathcal{R}_0$ (Eq. (23)) is the basic reproduction number of system (19), "indicating that an epidemic cannot be totally eliminated if each individual adopts the best response", while under the smoothed best response the rate of vaccination stays positive when $0 < \beta I/N^q < \alpha$ and "for properly chosen $\phi$ and $k$, the epidemic can be eliminated"; and that when $\alpha = 0$ "the smoothed best response is not as effective as the best response with respect to epidemic control" (after Eq. (24)).

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

$\mathcal{R}_0$ is the basic reproduction number of an SIR model whose susceptible pool at the disease-free state is depleted by vaccination at rate $\phi\,s(-\alpha)$. Because $\tanh(k\alpha/2)$ increases with $k$ for $\alpha > 0$, $\mathcal{R}_0$ is increasing in $k$: the more precisely susceptibles respond to the payoff difference, the less they vaccinate when infection is rare and the harder it is to block initial spread. In the limit $k \to \infty$, $\mathcal{R}_0 \to \beta A/((A/d)^q (r+d)\, d)$, the value without vaccination. Existence of $E_1$ follows by reducing the equilibrium equations to the intersection of a decreasing and an increasing function of an auxiliary variable; stability follows from the Routh–Hurwitz conditions on the Jacobian.

When $\alpha = 0$, Eq. (24) gives $\mathcal{R}_0 = \beta A/((A/d)^q (r+d)(d + \phi/2))$. Derived here, not stated in the source: this exceeds $\beta A/((A/d)^q (r+d)(d + \phi))$, the source's $\mathcal{R}_0^{Bp}$ of system (18), and for some $\beta < 0$ or $r < 0$ the statement fails. For $r < 0$, $\Gamma$ is not positively invariant: from $(S, I, R, V) = (A/(2d), A/(2d), 0, 0) \in \Gamma$, $\dot R = rI < 0$. For $\beta > 0$ and $-d < r < 0$ close enough to $-d$, $\mathcal{R}_0 > 1$, since $S_0^*$ does not depend on $r$, but $\dot R = 0$ forces $R = rI/d < 0$ at every equilibrium with $I > 0$, so no endemic equilibrium lies in $\Gamma$. For $\beta > 0$ and $r < -d$, $\mathcal{R}_0 < 0 < 1$, but near $E_0$ the infected equation reads $\dot I = (\beta S/N^q - (r+d)) I$ with $\beta S_0^*/(A/d)^q - (r+d) > 0$, so $E_0$ is unstable. For $\beta < 0$ and $r \ge 0$, the new-infection matrix $F = (\beta S_0^*/(A/d)^q)$ is negative, outside the next-generation method's assumption $F \ge 0$, and $\rho(F V^{-1}) = |\mathcal{R}_0| \ne \mathcal{R}_0$ with $V = (r + d)$. Finally, the origin lies in $\Gamma$, and there $\beta S I/N^q$ is $0/0$ for $q > 0$; on $\mathbb{R}^4_+$ it extends continuously by $0$, since $S I/N^q \le N^{2-q}$, and $S\varphi$ vanishes there too.

## Sources

- F. Xu, R. Cressman, "Disease control through voluntary vaccination decisions based on the smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734, Equations (1)–(8), (23)–(24), Theorems 1 and 2 and the proof of Theorem 2, Section 4 (systems (18)–(19) and the discussion of $\mathcal{R}_0$ in $k$ and $\alpha$), <https://doi.org/10.1155/2014/825734>, PMCID PMC3947699.
