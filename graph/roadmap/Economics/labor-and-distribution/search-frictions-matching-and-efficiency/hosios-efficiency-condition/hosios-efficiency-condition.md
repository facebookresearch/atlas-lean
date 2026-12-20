# Hosios efficiency condition for search and matching markets

Search equilibrium satisfies the planner's steady-state optimality condition exactly when the worker's bargaining share equals the matching elasticity with respect to unemployment. Precisely, in the [random search and matching model](random-search-matching-model.md), let $\theta^*\gt 0$ be an equilibrium tightness. Then $\theta^*$ satisfies the planner's steady-state optimality condition, that is, it is a planner steady-state tightness, if and only if

$$\beta=\eta(\theta^*).$$

This is the continuous-time version with a positive discount rate $r$. Hosios (1990) derives the sharing rule in a discrete-time model with a zero discount rate, by comparing steady states; Acemoglu's lecture notes and the survey of Rogerson, Shimer and Wright give the condition with discounting.

In particular, for a Cobb–Douglas matching function $M(u,v)=Au^{\eta}v^{1-\eta}$ with $A\gt 0$ and $0\lt \eta\lt 1$, the elasticity $\eta(\theta)=\eta$ is constant, so an equilibrium tightness $\theta^*\gt 0$ is a planner steady-state tightness if and only if $\beta=\eta$.

## Depends on

- [Random search and matching model](random-search-matching-model.md)

## Proof

*Planner condition.* With current-value Hamiltonian $H=y(1-u)+zu-c\theta u+\mu\big(\delta(1-u)-\theta q(\theta)u\big)$ and $\frac{d}{d\theta}\theta q(\theta)=(1-\eta(\theta))q(\theta)$, the condition $\partial H/\partial\theta=0$ gives $\mu=-c/\big((1-\eta)q\big)$, and the steady-state costate equation $r\mu=\partial H/\partial u$ gives $\mu(r+\delta+\theta q)=-(y-z)-c\theta$. Eliminating $\mu$ yields the planner's steady-state optimality condition that defines a planner steady-state tightness on the model page.

*Equivalence.* Suppose $\theta^*$ satisfies the job-creation condition. Subtracting it from the planner condition at $\theta^*$ shows that $\theta^*$ satisfies the planner condition if and only if

$$\big(\beta-\eta(\theta^*)\big)(y-z)=\big(\eta(\theta^*)-\beta\big)c\theta^*,\quad\text{that is}\quad\big(\beta-\eta(\theta^*)\big)(y-z+c\theta^*)=0.$$

Since $y-z+c\theta^*\gt 0$, this holds exactly when $\beta=\eta(\theta^*)$.

*Cobb–Douglas case.* Here $M(1/\theta,1)=A\theta^{-\eta}$, so $q(\theta)=A\theta^{-\eta}$, $\theta q'(\theta)/q(\theta)=-\eta$, and $\eta(\theta)=\eta$ for every $\theta$; $M$ is continuously differentiable, concave, homogeneous of degree one, and strictly increasing in both arguments, so it satisfies the model's assumptions. The equivalence above at $\theta^*$ then reads $\beta=\eta$. $\blacksquare$

## Sources

- Arthur J. Hosios, *On the Efficiency of Matching and Related Models of Search and Unemployment*, *The Review of Economic Studies* 57(2):279–298, 1990, [doi:10.2307/2297382](https://doi.org/10.2307/2297382), Section 2 (p. 281: the common discount rate is set to zero so that steady states can be compared directly) and Section 3 (pp. 284–286: the efficiency conditions (12)–(13) and the sharing rule (14), under which the worker's share equals the elasticity of the matching technology with respect to unemployment), for the zero-discount condition.
- Daron Acemoglu, *Labor Economics, 14.661. Lectures 11-13: Search, Matching and Unemployment*, lecture slides, MIT, December 5, 7 and 12, 2017, MIT OpenCourseWare 14.661 Fall 2017, [ocw.mit.edu](https://ocw.mit.edu/courses/14-661-labor-economics-i-fall-2017/e1fd925bb0b2ab9452147baee5c1b0b5_MIT14_661F17_lec11_13.pdf), slides 64–67 (the planner's problem without discounting and the Hosios condition $\beta=\eta(\theta)$ as the condition for efficiency) and slides 68–70 (efficiency with discounting: the planner maximizes the discounted surplus subject to the law of motion of employment, its solution $\frac{r+s+\eta(\theta)q(\theta)\theta}{q(\theta)[1-\eta(\theta)]}\gamma_0=y-z$ is compared with the equilibrium condition, and $\eta(\theta)=\beta$ decentralizes the constrained efficient allocation), with job-destruction rate $s$ and vacancy cost $\gamma_0$ in place of $\delta$ and $c$ here.
- Richard Rogerson, Robert Shimer, and Randall Wright, *Search-Theoretic Models of the Labor Market: A Survey*, NBER Working Paper 10655, August 2004, [doi:10.3386/w10655](https://doi.org/10.3386/w10655), Section 4.3, equation (39) (the bargaining equilibrium of the continuous-time model with discount rate $r$), and Section 8.2, equations (104)–(107) (the planner's problem for this model with discounting, its first-order and envelope conditions, and the conclusion that the bargaining equilibrium coincides with the planner's solution if and only if the Hosios condition holds).
- Economic Sciences Prize Committee of the Royal Swedish Academy of Sciences, *Markets with Search Frictions*, Scientific Background on the Sveriges Riksbank Prize in Economic Sciences in Memory of Alfred Nobel 2010, [nobelprize.org](https://www.nobelprize.org/uploads/2018/06/advanced-economicsciences2010.pdf), Section 2.2 and its footnote 1 (the Hosios condition, stated for a Cobb–Douglas matching function with constant elasticity) and Section 3.1 (the continuous-time benchmark model with discount rate $r$: the Beveridge curve (5), the free-entry condition (10), and the wage equation (13)).
