# Random search and matching model

The random search and matching model of the labor market is the following continuous-time model with free entry of vacancies and Nash wage bargaining.

- **Matching.** The labor force has mass $1$; $u$ is the unemployment rate and $v$ the vacancy rate. A matching function $M(u,v)$ gives the flow of new matches; it is continuously differentiable, concave, homogeneous of degree one, and strictly increasing in both arguments, with $M_u,M_v\gt 0$ on $(0,\infty)^2$. Market tightness is $\theta=v/u$. A vacancy fills at rate $q(\theta)=M(u,v)/v=M(1/\theta,1)$, an unemployed worker finds a job at rate $\theta q(\theta)$, and

    $$\eta(\theta)=-\frac{\theta q'(\theta)}{q(\theta)}\in(0,1)$$

    is the elasticity of $M$ with respect to $u$ at $(u,v)=(1/\theta,1)$; it lies in $(0,1)$ because Euler's theorem gives $uM_u+vM_v=M$ with both terms positive. Jobs end at rate $\delta\gt 0$, so steady-state unemployment is $u=\delta/(\delta+\theta q(\theta))$.
- **Payoffs and equilibrium.** A filled job produces $y$, an unemployed worker enjoys flow value $z\lt y$, a vacancy costs $c\gt 0$ per unit time, and everyone discounts at rate $r\gt 0$. Firms open vacancies until a vacancy has zero value, and wages split the match surplus by Nash bargaining with worker share $\beta\in(0,1)$, which gives $w=(1-\beta)z+\beta(y+c\theta)$. A steady-state *equilibrium tightness* is a $\theta\gt 0$ satisfying the job-creation condition

    $$(1-\beta)(y-z)=\frac{c}{q(\theta)}\big(r+\delta+\beta\theta q(\theta)\big).$$

- **Planner's condition.** A planner who faces the same matching frictions chooses $\theta(t)$ to maximize

    $$\int_0^\infty e^{-rt}\big(y(1-u)+zu-c\theta u\big)\,dt\quad\text{subject to}\quad\dot u=\delta(1-u)-\theta q(\theta)u.$$

    A *planner steady-state tightness* is a $\theta\gt 0$ satisfying the planner's steady-state optimality condition, obtained from the current-value Hamiltonian of this problem, with control $\theta$ and state $u$, by setting its derivative in $\theta$ to zero and holding the costate constant:

    $$(1-\eta(\theta))(y-z)=\frac{c}{q(\theta)}\big(r+\delta+\eta(\theta)\theta q(\theta)\big).$$

    The definition records this necessary condition only; it does not assert that a path at this tightness solves the planner's problem.

## Depends on

- [Steady-state unemployment](../../steady-state-unemployment/steady-unemployment.md)

## Sources

- Economic Sciences Prize Committee of the Royal Swedish Academy of Sciences, *Markets with Search Frictions*, Scientific Background on the Sveriges Riksbank Prize in Economic Sciences in Memory of Alfred Nobel 2010, [nobelprize.org](https://www.nobelprize.org/uploads/2018/06/advanced-economicsciences2010.pdf), Section 3.1, for the continuous-time model with discount rate $r$: the matching function and tightness, steady-state unemployment (the Beveridge curve (5)), free entry of vacancies (10), and the Nash-bargained wage (13), which combine into the job-creation condition above.
- Daron Acemoglu, *Labor Economics, 14.661. Lectures 11-13: Search, Matching and Unemployment*, lecture slides, MIT, December 5, 7 and 12, 2017, MIT OpenCourseWare 14.661 Fall 2017, [ocw.mit.edu](https://ocw.mit.edu/courses/14-661-labor-economics-i-fall-2017/e1fd925bb0b2ab9452147baee5c1b0b5_MIT14_661F17_lec11_13.pdf), slides 56–58 (the steady-state equilibrium: the Beveridge curve, job creation with zero profits, the wage $w=(1-\beta)z+\beta[\cdots+\theta\gamma_0]$, and the combined job-creation condition with discount rate $r$) and slides 68–69 (the planner who maximizes the discounted surplus subject to the law of motion of employment, and its steady-state solution), for the job-creation and planner conditions above.
- Richard Rogerson, Robert Shimer, and Randall Wright, *Search-Theoretic Models of the Labor Market: A Survey*, NBER Working Paper 10655, August 2004, [doi:10.3386/w10655](https://doi.org/10.3386/w10655), Section 4.3, equation (39) (the equilibrium condition with discount rate $r$), and Section 8.2, equations (104)–(107) (the planner's problem with discounting and its optimality condition).
- Arthur J. Hosios, *On the Efficiency of Matching and Related Models of Search and Unemployment*, *The Review of Economic Studies* 57(2):279–298, 1990, [doi:10.2307/2297382](https://doi.org/10.2307/2297382), Section 2 (pp. 281–284: a discrete-time matching model with a zero discount rate, so that steady states are compared directly) and Section 3 (pp. 284–286: the planner's comparison and the sharing rule (14)).
