# Hosios efficiency condition for search and matching markets

Search equilibrium satisfies the planner's steady-state optimality condition exactly when the worker's bargaining share equals the matching elasticity with respect to unemployment. Precisely, in the [random search and matching model](random-search-matching-model.md), let $\theta^*\gt 0$ be an equilibrium tightness. Then $\theta^*$ satisfies the planner's steady-state optimality condition, that is, it is a planner steady-state tightness, if and only if

$$\beta=\eta(\theta^*).$$

In particular, for a Cobb–Douglas matching function $M(u,v)=Au^{\eta}v^{1-\eta}$ with $A\gt 0$ and $0\lt \eta\lt 1$, the equilibrium tightness and the planner steady-state tightness are each unique, and they coincide if and only if $\beta=\eta$.

## Depends on

- [Random search and matching model](random-search-matching-model.md)

## Proof

*Planner condition.* With current-value Hamiltonian $H=y(1-u)+zu-c\theta u+\mu\big(\delta(1-u)-\theta q(\theta)u\big)$ and $\frac{d}{d\theta}\theta q(\theta)=(1-\eta(\theta))q(\theta)$, the condition $\partial H/\partial\theta=0$ gives $\mu=-c/\big((1-\eta)q\big)$, and the steady-state costate equation $r\mu=\partial H/\partial u$ gives $\mu(r+\delta+\theta q)=-(y-z)-c\theta$. Eliminating $\mu$ yields the planner's steady-state optimality condition that defines a planner steady-state tightness on the model page.

*Equivalence.* Suppose $\theta^*$ satisfies the job-creation condition. Subtracting it from the planner condition at $\theta^*$ shows that $\theta^*$ satisfies the planner condition if and only if

$$\big(\beta-\eta(\theta^*)\big)(y-z)=\big(\eta(\theta^*)-\beta\big)c\theta^*,\quad\text{that is}\quad\big(\beta-\eta(\theta^*)\big)(y-z+c\theta^*)=0.$$

Since $y-z+c\theta^*\gt 0$, this holds exactly when $\beta=\eta(\theta^*)$.

*Cobb–Douglas case.* Here $q(\theta)=A\theta^{-\eta}$ and $\eta(\theta)=\eta$. The right-hand side of each condition, $\frac{c\theta^\eta}{A}(r+\delta)+\kappa c\theta$ with $\kappa=\beta$ or $\kappa=\eta$, increases strictly and continuously from $0$ to $\infty$, while each left-hand side is a positive constant. So each condition has exactly one solution, and the two solutions coincide exactly when $\beta=\eta$. $\blacksquare$

## Sources

- Arthur J. Hosios, "On the Efficiency of Matching and Related Models of Search and Unemployment", *The Review of Economic Studies* 57(2):279–298, 1990, [doi:10.2307/2297382](https://doi.org/10.2307/2297382), Sections 2–3, which derive the condition by comparing steady states.
- Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition, MIT Press, 2000, Chapter 8, for the continuous-time planner problem with discounting used here.
