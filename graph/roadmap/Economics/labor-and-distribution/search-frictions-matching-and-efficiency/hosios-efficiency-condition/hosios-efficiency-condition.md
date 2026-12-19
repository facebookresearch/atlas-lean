# Hosios efficiency condition for search and matching markets

Search equilibrium satisfies the planner's steady-state optimality condition exactly when the worker's bargaining share equals the matching elasticity with respect to unemployment. Precisely, in the [random search and matching model](random-search-matching-model.md), let $\theta^*\gt 0$ be an equilibrium tightness. Then $\theta^*$ satisfies the planner's steady-state optimality condition, that is, it is a planner steady-state tightness, if and only if

$$\beta=\eta(\theta^*).$$

This is the continuous-time version with a positive discount rate $r$. Hosios (1990) derives the sharing rule in a discrete-time model with a zero discount rate, by comparing steady states; with $r\gt 0$, the equivalence follows directly from the job-creation and planner conditions of the model page, as the proof below shows.

In particular, for a Cobb–Douglas matching function $M(u,v)=Au^{\eta}v^{1-\eta}$ with $A\gt 0$ and $0\lt \eta\lt 1$, the equilibrium tightness and the planner steady-state tightness are each unique, and they coincide if and only if $\beta=\eta$.

## Depends on

- [Random search and matching model](random-search-matching-model.md)

## Proof

*Planner condition.* With current-value Hamiltonian $H=y(1-u)+zu-c\theta u+\mu\big(\delta(1-u)-\theta q(\theta)u\big)$ and $\frac{d}{d\theta}\theta q(\theta)=(1-\eta(\theta))q(\theta)$, the condition $\partial H/\partial\theta=0$ gives $\mu=-c/\big((1-\eta)q\big)$, and the steady-state costate equation $r\mu=\partial H/\partial u$ gives $\mu(r+\delta+\theta q)=-(y-z)-c\theta$. Eliminating $\mu$ yields the planner's steady-state optimality condition that defines a planner steady-state tightness on the model page.

*Equivalence.* Suppose $\theta^*$ satisfies the job-creation condition. Subtracting it from the planner condition at $\theta^*$ shows that $\theta^*$ satisfies the planner condition if and only if

$$\big(\beta-\eta(\theta^*)\big)(y-z)=\big(\eta(\theta^*)-\beta\big)c\theta^*,\quad\text{that is}\quad\big(\beta-\eta(\theta^*)\big)(y-z+c\theta^*)=0.$$

Since $y-z+c\theta^*\gt 0$, this holds exactly when $\beta=\eta(\theta^*)$.

*Cobb–Douglas case.* Here $M(1/\theta,1)=A\theta^{-\eta}$, so $q(\theta)=A\theta^{-\eta}$, $\theta q'(\theta)/q(\theta)=-\eta$, and $\eta(\theta)=\eta$ for every $\theta$; $M$ is continuously differentiable, concave, homogeneous of degree one, and strictly increasing in both arguments, so it satisfies the model's assumptions. Substituting $c/q(\theta)=c\theta^{\eta}/A$, both conditions take the form

$$(1-\kappa)(y-z)=\frac{c(r+\delta)}{A}\,\theta^{\eta}+\kappa c\,\theta,$$

with $\kappa=\beta$ for the job-creation condition and $\kappa=\eta$ for the planner condition. The left side is a positive constant because $\kappa\in(0,1)$ and $y\gt z$. The right side is continuous and strictly increasing on $(0,\infty)$, tends to $0$ as $\theta\to0$, and tends to $\infty$ as $\theta\to\infty$. By the intermediate value theorem each condition has a solution, and by strict monotonicity exactly one. The two equations coincide when $\beta=\eta$, and by the equivalence above their solutions coincide only if $\beta=\eta$. $\blacksquare$

## Sources

- Arthur J. Hosios, *On the Efficiency of Matching and Related Models of Search and Unemployment*, *The Review of Economic Studies* 57(2):279–298, 1990, [doi:10.2307/2297382](https://doi.org/10.2307/2297382), Section 2 (p. 281: the common discount rate is set to zero so that steady states can be compared directly) and Section 3 (pp. 284–286: the efficiency conditions (12)–(13) and the sharing rule (14), under which the worker's share equals the elasticity of the matching technology with respect to unemployment), for the zero-discount condition.
- Economic Sciences Prize Committee of the Royal Swedish Academy of Sciences, *Markets with Search Frictions*, Scientific Background on the Sveriges Riksbank Prize in Economic Sciences in Memory of Alfred Nobel 2010, [nobelprize.org](https://www.nobelprize.org/uploads/2018/06/advanced-economicsciences2010.pdf), Section 2.2 and its footnote 1 (the Hosios condition, stated for a Cobb–Douglas matching function with constant elasticity) and Section 3.1 (the continuous-time benchmark model with discount rate $r$: the Beveridge curve (5), the free-entry condition (10), and the wage equation (13)).
- Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition, MIT Press, 2000, Chapter 8, for the continuous-time planner problem with discounting; no section or page locator is given because the book was not read, and the proof above does not rely on it (not read; unverified).
