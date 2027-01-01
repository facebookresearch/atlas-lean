# Steady state of the investor-type masses when high-type investors outnumber the asset supply

Consider the [investor-type mass dynamics](investor-type-masses.md) with parameters satisfying

$$\lambda > 0, \quad \rho > 0, \quad \lambda_u > 0, \quad \lambda_d > 0, \quad 0 < s < y, \qquad\text{where } y = \frac{\lambda_u}{\lambda_u + \lambda_d}.$$

Then the system has exactly one [steady state](steady-state-investor-type-masses.md) $(\mu_{ho}, \mu_{hn}, \mu_{lo}, \mu_{ln}) \in [0, 1]^4$. Its component $\mu_{lo}$ is the unique root in $(0, 1)$ of

$$Q(x) = 2\lambda x^2 + \bigl(2\lambda(y - s) + \rho + \lambda_u + \lambda_d\bigr)x - \lambda_d s,$$

and

$$\mu_{ho} = s - \mu_{lo}, \qquad \mu_{hn} = y - s + \mu_{lo}, \qquad \mu_{ln} = 1 - y - \mu_{lo},$$

with all four components in $(0, 1)$.

This page states the part of the source's Proposition 1 for positive intensities and $0 < s < y$: the existence and uniqueness of a steady state. The source's Proposition 1 also covers the case $y \le s$, and convergence to the steady state of the solution from every admissible initial condition. Neither of these is stated here.

## Depends on

- [Steady-state investor-type masses](steady-state-investor-type-masses.md)

## Proof depends on

- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Proof

All divisions below are by $\lambda_u + \lambda_d > 0$ or by $2\lambda > 0$.

1. *Low-type mass.* For any point, adding the right-hand sides of the equations for $\dot\mu_{lo}$ and $\dot\mu_{ln}$ gives

    $$-\lambda_u(\mu_{lo} + \mu_{ln}) + \lambda_d(\mu_{ho} + \mu_{hn}) = -\lambda_u \mu_l + \lambda_d(1 - \mu_l),$$

    where $\mu_l = \mu_{lo} + \mu_{ln}$ and the total-mass constraint is used. At a steady state this vanishes, so $\mu_l = \lambda_d/(\lambda_u + \lambda_d) = 1 - y$.

2. *Reduction to $\mu_{lo}$.* With $x = \mu_{lo}$, the owner constraint gives $\mu_{ho} = s - x$, step 1 gives $\mu_{ln} = 1 - y - x$, and the total-mass constraint gives $\mu_{hn} = y - s + x$. Since $y > s$, $\mu_{hn} > \mu_{lo}$, so $\mu_m = \mu_{lo} = x$. Substituting into the equation for $\dot\mu_{lo}$, its right-hand side becomes

    $$-2\lambda(y - s + x)x - \rho x - \lambda_u x + \lambda_d(s - x) = -Q(x).$$

3. *Sign facts.* $Q(0) = -\lambda_d s < 0$. Also $Q(1) = 2\lambda(1 + y - s) + \rho + \lambda_u + \lambda_d(1 - s) > 0$, since $y > s$ and $s < y < 1$. By the intermediate value theorem, $Q$ has a root in $(0, 1)$. The product of the two roots of $Q$ is $-\lambda_d s/(2\lambda) < 0$, so $Q$ has exactly one positive root, and $Q$ has exactly one root in $[0, 1]$.
4. *Positivity of the other masses.* $Q(s) = 2\lambda s^2 + (2\lambda(y - s) + \rho + \lambda_u)s > 0$. Since $Q < 0$ on $[0, \mu_{lo})$ and $Q > 0$ on $(\mu_{lo}, \infty)$, this gives $\mu_{lo} < s$, that is, $\mu_{ho} > 0$. Using $(\lambda_u + \lambda_d)(1 - y) = \lambda_d$,

    $$Q(1 - y) = 2\lambda(1 - y)^2 + (2\lambda(y - s) + \rho)(1 - y) + \lambda_d(1 - s) > 0,$$

    so $\mu_{lo} < 1 - y$, that is, $\mu_{ln} > 0$. Finally $\mu_{hn} = y - s + \mu_{lo} > 0$. The four components are positive and sum to 1, so each lies in $(0, 1)$.

5. *All six conditions hold.* The constraints hold by construction. The right-hand side for $\dot\mu_{lo}$ vanishes by step 2. At every point, the right-hand side for $\dot\mu_{ho}$ is the negative of the one for $\dot\mu_{lo}$, and the one for $\dot\mu_{ln}$ is the negative of the one for $\dot\mu_{hn}$. The right-hand side for $\dot\mu_{hn}$ minus the one for $\dot\mu_{lo}$ equals $\lambda_u \mu_l - \lambda_d(1 - \mu_l)$, which vanishes when $\mu_l = 1 - y$. So the point is a steady state.
6. *Uniqueness.* By steps 1 and 2, every steady state in $[0, 1]^4$ has $Q(\mu_{lo}) = 0$ with $\mu_{lo} \in [0, 1]$. By step 3 this determines $\mu_{lo}$, and step 2 determines the other components.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>: Section 1, equations (1)–(6); Proposition 1; Appendix, proof of Proposition 1 (p. 1836), which takes $y > s$ and derives the quadratic (A.1)–(A.2), the signs of $Q(0)$, $Q(1)$, $Q(s)$, $Q(1 - y)$ and the positivity of the four masses.
