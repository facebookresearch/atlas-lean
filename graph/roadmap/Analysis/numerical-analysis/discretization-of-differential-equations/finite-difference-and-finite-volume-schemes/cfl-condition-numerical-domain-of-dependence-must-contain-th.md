# The CFL bound is necessary for pointwise convergence of explicit advection schemes on the line

Let $a \in \mathbb{R}$ be the advection speed, $T > 0$ the observation time, $\lambda > 0$ the fixed ratio
$\Delta t/\Delta x$ of time step to grid spacing, and $r \ge 0$ an integer, the stencil radius. For each refinement level
$n \in \mathbb{N} = \{0, 1, 2, \dots\}$ and each step $m \in \mathbb{N}$, let $S_{n,m}$ map real sequences
$u = (u_j)_{j \in \mathbb{Z}}$ to real sequences, with
[stencil radius](cfl-condition-numerical-domain-of-dependence-mus/is-local-stencil.md) $r$: $(S_{n,m} u)_j = (S_{n,m} v)_j$
whenever $u_{j+k} = v_{j+k}$ for every integer $k$ with $\lvert k \rvert \le r$. The maps need not be linear, and they may
change with $n$ and with $m$.

At level $n$, take the time step $\Delta t_n = T/(n+1)$ and the grid spacing $\Delta x_n = \Delta t_n/\lambda = T/(\lambda(n+1))$.
For an initial profile $f \colon \mathbb{R} \to \mathbb{R}$, sample it pointwise, $u_j = f(j\,\Delta x_n)$ for $j \in \mathbb{Z}$,
[apply](cfl-condition-numerical-domain-of-dependence-mus/advance.md) $S_{n,0}, S_{n,1}, \dots, S_{n,n}$ in this order, and let
$Q_n(f)$, the [refined value](cfl-condition-numerical-domain-of-dependence-mus/refined-value.md), be the entry at index $0$ of
the result: the computed value at $x = 0$ after $n + 1$ steps, at time $T$.

If $r < \lvert a \rvert \lambda$, that is $\lvert a \rvert \Delta t_n/\Delta x_n > r$, then there is an infinitely differentiable
$f \colon \mathbb{R} \to \mathbb{R}$ such that $Q_n(f)$ does not tend to $f(-aT)$ as $n \to \infty$. Here $q(x, t) = f(x - at)$
satisfies $q_t + a q_x = 0$ at every $(x, t) \in \mathbb{R}^2$, and $f(-aT) = q(0, T)$ is its value at the observation point.

## Remarks

The source's claims beyond the statement above. The first slide titled *The CFL Condition* (p. 9 of the PDF) states the
condition for any numerical method and any PDE: a method can converge only if, at least as $\Delta t$ and $\Delta x$ tend
to zero, its numerical domain of dependence includes the PDE's true domain of dependence.

## Related topics

- [Discrete-time dynamical system (input-driven state-update map)](../../../control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)

## Sources

- AMath 574 Notes: Conservation Laws and Finite Volume Methods (lecture 5) — R. J. LeVeque, University of Washington AMath 574, January 19, 2011 (after Finite Volume Methods for Hyperbolic Problems, Sec. 4.4), slides 'The CFL Condition' and 'Numerical domain of dependence', p. 9 of the PDF. <https://faculty.washington.edu/rjl/classes/hyperbolic2013/am574w2011/am574lecture5nup3.pdf>
