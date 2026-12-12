# Global attractivity conjecture for the Mackey-Glass hematopoiesis delay equation

For the Mackey–Glass delay equation of blood-cell production, it is open whether the positive equilibrium attracts every positive solution exactly when it is locally asymptotically stable; Liz, Trofimchuk and Trofimchuk refer to this as the conjecture on the equivalence of local and global asymptotic stability for Mackey–Glass type equations.

**Equation.** Let $\beta>\gamma>0$, $n>1$ and $\tau>0$. For $x(t)>0$,

$$x'(t)=-\gamma x(t)+\frac{\beta\,x(t-\tau)}{1+x(t-\tau)^n},$$

with continuous initial functions $\varphi:[-\tau,0]\to[0,\infty)$, $\varphi(0)>0$; the corresponding solutions stay positive for $t>0$. The unique positive equilibrium is $x^*=(\beta/\gamma-1)^{1/n}$. With $f(x)=x/(1+x^n)$ and

$$q=\beta f'(x^*)=\frac{\gamma\bigl(n\gamma-(n-1)\beta\bigr)}{\beta},$$

the linearization $y'(t)=-\gamma y(t)+q\,y(t-\tau)$ shows that $x^*$ is locally asymptotically stable if and only if either $q\ge-\gamma$, or $q<-\gamma$ and

$$\tau<\tau_c=\frac{\arccos(\gamma/q)}{\sqrt{q^2-\gamma^2}} .$$

**Question.** Is $x^*$ globally attracting for all positive solutions whenever it is locally asymptotically stable, that is, for all $(\beta,\gamma,n,\tau)$ in the region above?

## What would settle it

A proof that local asymptotic stability implies global attraction on the stated set of initial functions for all $\beta>\gamma>0$, $n>1$, $\tau>0$; or explicit parameters in the local stability region together with a solution that does not converge to $x^*$, established rigorously.

## Status

Status (as of 2026-12-12): Open problem as posed by Liz, Trofimchuk and Trofimchuk (2002, Abstract). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Liz, Trofimchuk and Trofimchuk study Mackey–Glass type equations near the boundary of absolute stability and describe their result as giving "additional insight to the conjecture about the equivalence between local and global asymptotical stabilities in the Mackey–Glass type delay differential equations". Mackey and Glass introduced the equation. Gopalsamy, Kulenović and Ladas obtained sufficient conditions for global attractivity of the positive equilibrium. Liz, Tkachenko and Trofimchuk gave a global stability criterion for scalar delay equations covering Mackey–Glass type equations, and Liz and Röst bounded the global attractor for unimodal feedback. For Wright's equation, whose feedback is monotone, Bánhelyi, Csendes, Krisztin and Neumaier proved global attractivity of the zero solution on a parameter range by a computer-assisted method. Bartha, Krisztin and Vígh constructed orbitally asymptotically stable periodic orbits of the Mackey–Glass equation for large $n$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the delay equation with its phase space of continuous nonnegative initial functions on $[-\tau,0]$ positive at $0$, the equilibrium $x^*$, the local stability region given by $q$ and $\tau_c$, and global attraction ($x(t)\to x^*$ for every admissible initial function). The open problem is the proposition `LocallyAsympStable β γ n τ → ∀ φ admissible, Tendsto (sol φ) atTop (𝓝 xstar)`.

## Sources

- E. Liz, E. Trofimchuk and S. Trofimchuk, *Mackey–Glass type delay differential equations near the boundary of absolute stability*, Journal of Mathematical Analysis and Applications 275 (2002), 747–760, Abstract. <https://doi.org/10.1016/S0022-247X(02)00416-X>
- M. C. Mackey and L. Glass, *Oscillation and chaos in physiological control systems*, Science 197 (1977), 287–289. <https://doi.org/10.1126/science.267326>
- K. Gopalsamy, M. R. S. Kulenović and G. Ladas, *Oscillations and global attractivity in models of hematopoiesis*, Journal of Dynamics and Differential Equations 2 (1990), 117–132. <https://doi.org/10.1007/BF01057415>
- E. Liz, V. Tkachenko and S. Trofimchuk, *A global stability criterion for scalar functional differential equations*, SIAM Journal on Mathematical Analysis 35 (2003), 596–622. <https://doi.org/10.1137/S0036141001399222>
- E. Liz and G. Röst, *On the global attractor of delay differential equations with unimodal feedback*, Discrete and Continuous Dynamical Systems 24 (2009), 1215–1224. <https://doi.org/10.3934/dcds.2009.24.1215>
- B. Bánhelyi, T. Csendes, T. Krisztin and A. Neumaier, *Global attractivity of the zero solution for Wright's equation*, SIAM Journal on Applied Dynamical Systems 13 (2014), 537–563. <https://doi.org/10.1137/120904226>
- F. A. Bartha, T. Krisztin and A. Vígh, *Stable periodic orbits for the Mackey–Glass equation*, Journal of Differential Equations 296 (2021), 15–49. <https://doi.org/10.1016/j.jde.2021.05.052>
