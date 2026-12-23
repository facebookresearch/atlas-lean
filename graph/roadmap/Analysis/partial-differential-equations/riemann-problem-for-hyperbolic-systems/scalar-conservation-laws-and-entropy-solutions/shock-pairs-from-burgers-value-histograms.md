# Shock pairs from Burgers value histograms

Consider periodic inviscid Burgers flow $u_t+(u^2/2)_x=0$ on a circle of known length. At a regular time $t_0$ assume there are finitely many noninteracting entropy shocks on $C^1$ curves and the solution is $C^1$ up to each side on the intervening pieces in a time neighborhood. Continuous piece boundaries are allowed. Observe the **unlabeled value histogram** $\rho_t=u(\cdot,t)_\#dx$ (ordinary, not normalized, length). No shock position or trace is observed. Its weak time derivative $\sigma$ at $t_0$ is specified by $\int\eta\,d\sigma=\left.\frac d{dt}\int\eta(u(x,t))\,dx\right|_{t=t_0}$ for smooth compactly supported tests.

This derivative identifies exactly the set of shock trace values. It also determines a finite integer problem describing all multisets of ordered shock traces compatible with the derivative. Suppose there are $m\ge2$ distinct trace values $v_1<\cdots<v_m$ and let $r$ be the dimension over $\mathbb Q$ of the span of their differences $v_i-v_1$. On this fixed value set, **every multiset is uniquely identified** if and only if $m\le r+2$. When this fails, some individual multisets can still be identified: the integer changes preserving the data must also preserve nonnegativity. The lattice of integer changes before imposing nonnegativity has rank $\binom{m-r-1}{2}$ (zero for $m-r-1<2$). Distinct compatible multisets can in fact occur in periodic solutions with identical histograms throughout a nonempty time interval. This is an assertion about what the derivative alone can identify; it does not assert that every multiset fits an arbitrary *prespecified* initial histogram or retains particular positions.

## Depends on

- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md): for the Burgers flux an entropy shock jumps down from a higher left state to a lower right state.

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md): the shock speed $(h+l)/2$, used for the contribution of each shock to $\sigma$.

## Expansion

- The histogram derivative of a single entropy shock with traces $l<h$: Lebesgue measure on $(l,h)$ minus atoms of mass $(h-l)/2$ at $l$ and $h$; hence $\sigma$ determines the set of trace values.
- The compatible multisets are exactly the nonnegative integer solutions $N_{ij}$ of the vertex equations at the trace values (density jumps and atom masses).
- Uniform uniqueness on a fixed value set holds if and only if $m\le r+2$, and the lattice of integer changes has rank $\binom{m-r-1}{2}$.
- Any two compatible multisets occur in periodic entropy solutions with identical histograms on a nonempty time interval.
- Eulerian circuits in connected balanced directed multigraphs, and short-time classical solutions of Burgers' equation by characteristics, used in the realization.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.6)–(12.1.8), printed pp. 351–352, for the conservation law and shock speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the quadratic entropy jump calculation and inequality. The sign check is posed as an exercise in Exercise 12.1.1, printed p. 353. The histogram derivative for general tests, integer inverse and periodic movie construction are deductions here.
