# Adjoint gradient of the time-integrated dengue reproduction number

For dengue in a homogeneously mixed susceptible human population, the basic reproduction number driven by the adult female *Aedes* population $A$ is

$$R_0 = \frac{A}{N_H}\, n_B^2\, \gamma_{a,e}^2\, \phi_{HV}\phi_{VH}\, \gamma_{a,d}^{-1}\, \eta_H^{-1}\Big(1 + \frac{\gamma_{a,d}}{\gamma_V}\Big)^{-1},$$

where $N_H$ is the human population, $\eta_H^{-1}$ and $\gamma_V^{-1}$ are the intrinsic and extrinsic incubation periods, $\gamma_{a,d}$ is the adult mosquito mortality rate, $\gamma_{a,e}^{-1}$ the gonotrophic cycle length, $n_B$ the number of bites per gonotrophic cycle, and $\phi_{VH},\phi_{HV}$ the per-bite transmission probabilities. Every factor except $N_H$ may depend on time, for instance through temperature, so $R_0(x(t),t)$ varies in time both directly and through the stage-structured mosquito state $x(t)$: eggs, larvae, pupae and adults, each with $J$ substates, $A$ being the sum of the adult substates.

Interventions (larvicide, adulticide, breeding-site removal) are encoded by timing parameters $p$ that switch on fixed temporal profiles of added mortality or reduced capacity. The scheduling problem is

$$\min_p\ F(p) = \int_0^T R_0\big(x(t;p),t\big)\,dt \quad\text{subject to}\quad h(x,\dot x,p,t) = 0,\ \ g(x(0)) = 0.$$

**Theorem (adjoint formula).** Let $T \ge 0$ and let $U \subseteq \mathbb{R}^m$ be an open set of timing vectors containing $p$. For each $q \in U$ let $x(t;q)$ be a forward solution on $[0,T]$ with velocity $\dot x(t;q)$, so that $h(x(t;q),\dot x(t;q),q,t) = 0$ for $t \in [0,T]$, with an initial state $x(0;q) = x_0$ that does not depend on $q$ and satisfies $g(x_0) = 0$. Assume that for each $t \in [0,T]$, $h$ is continuously differentiable in $(x,\dot x,p)$ and $R_0$ is continuously differentiable in $x$; that $R_0$ and $\partial_x R_0$ are continuous in $(x,t)$; that $x(t;q)$ is continuous in $(q,t)$ and differentiable in $q$, with $\partial_q x$ continuous in $(q,t)$; that $\dot x(t;q)$ is differentiable in $q$ at $p$, with $\partial_p \dot x$ continuous in $t$; and that $\tfrac{d}{dt}\,\partial_p x = \partial_p \dot x$ on $(0,T)$. Assume that $\partial_{\dot x} h$ along the trajectory at $p$ is continuous on $[0,T]$ and differentiable on $(0,T)$, with its derivative $\tfrac{d}{dt}(\partial_{\dot x} h)$ continuous on $[0,T]$. Let $\lambda$ be continuous on $[0,T]$ and differentiable on $(0,T)$, with $\dot\lambda$ continuous on $[0,T]$, and let it solve on $(0,T)$ the backward adjoint system

$$\dot\lambda^{\top}\,\partial_{\dot x} h = \lambda^{\top}\big(\partial_x h - \tfrac{d}{dt}(\partial_{\dot x} h)\big) + \partial_x R_0, \qquad \lambda(T) = 0.$$

and let $t \mapsto \lambda(t)^{\top}\,\partial_p h(x,\dot x,p,t)$ be integrable on $[0,T]$, where $h$, its partial derivatives and $\partial_x R_0$ are evaluated along the trajectory at $p$. Then $F$ is differentiable at $p$ and

$$\frac{dF}{dp} = \int_0^T \lambda(t)^{\top}\, \partial_p h(x,\dot x,p,t)\,dt.$$

One forward solve of the mosquito model and one backward adjoint solve therefore give the full gradient with respect to all intervention times.

## Expansion

Add $\int_0^T \lambda^{\top} h\,dt = 0$ to $F$ and differentiate in $p$. The terms in $\partial_p x$ and $\partial_p \dot x$ are collected by integrating the $\dot x$-term by parts; the adjoint equation is chosen to cancel every coefficient of $\partial_p x$, and the terminal condition $\lambda(T) = 0$ together with $p$-independent initial data removes the boundary terms. What remains is the explicit dependence of the constraint on $p$. Because $R_0$ is linear in $A$, $\partial_x R_0$ is nonzero only in the adult compartments, so the adjoint is forced only through adults.

## Remarks

The source's claims beyond the statement above. Vajdi, Cohnstaedt, Scoglio and Shakeri (arXiv:2605.12441, Appendix, Theorem A.1): "Assume that $h$ is continuously differentiable with respect to $(x,\dot{x},p)$, that the initial condition does not depend on $p$, and that the objective $F(p)=\int_{0}^{T}R_{0}(x(t;p),t)\,dt$ is continuously differentiable with respect to $x$. Let $\lambda$ solve the adjoint system $\dot{\lambda}^{T}\partial_{\dot{x}}h=\lambda^{T}\big(\partial_{x}h-d_{t}(\partial_{\dot{x}}h)\big)+\partial_{x}R_{0},\qquad\lambda(T)=0$. Then $\frac{dF}{dp}=\int_{0}^{T}\lambda(t)^{T}\,\partial_{p}h(x,\dot{x},p,t)\,dt$." (displays set inline)

## Sources

- Aram Vajdi, Lee W. Cohnstaedt, Caterina M. Scoglio, Heman Shakeri, "Optimal scheduling of dengue vector control", arXiv (2026). Section 2 (reproduction number and optimization problem), Appendix (Theorem A.1, adjoint formula for the gradient). <https://doi.org/10.48550/arXiv.2605.12441>. Published version: Journal of Theoretical Biology 637 (2027), article 112617, <https://doi.org/10.1016/j.jtbi.2026.112617>; locators above refer to the arXiv version.
