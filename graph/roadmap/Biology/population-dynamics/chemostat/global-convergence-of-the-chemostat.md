# Global convergence of the chemostat

Let the dilution rate $D$, feed substrate concentration $S_f$, yield $y$ and Monod parameters $\mu_m, K_s$ be
positive real numbers. Write $\mu(S) = \mu_m S/(K_s + S)$ for the growth rate and $D_c = \mu(S_f)$ for the
critical dilution rate. For biomass $X$ and substrate concentration $S$ in the closed quadrant $X, S \ge 0$,
the single-species chemostat equations at time $t \ge 0$ (with right derivatives at $0$) are

$$
\frac{dX}{dt} = (\mu(S) - D) X, \qquad
\frac{dS}{dt} = D(S_f - S) - \frac{\mu(S) X}{y}.
$$

If $D < D_c$, every solution with $X(0) > 0$ and $S(0) \ge 0$ converges to the interior steady state:

$$
\lim_{t \to \infty} (X(t), S(t)) = (X^*, S^*), \qquad
S^* = \frac{D K_s}{\mu_m - D}, \qquad X^* = y(S_f - S^*).
$$

## Depends on

- [Michaelis–Menten rate law](../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [The chemostat vector field](vector-field.md)
- [An integral curve on a set of times](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/integral-curves-of-time-dependent-vector-fields/an-integral-curve-on-a-set-of-times.md)
- [Chemostat equilibria and the washout threshold](chemostat-equilibria-and-washout.md)
- [Interior steady state of the chemostat](interior-state.md)

## Proof depends on

- [Forward invariance and global existence for the chemostat](chemostat-invariance-and-global-existence.md)
- [Improved Picard–Lindelöf theorem with an integrated existence time](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/improved-picard-lindelof-theorem.md)
- [Chemostat: the total substrate equivalent relaxes to the feed](chemostat-total-substrate-reduction.md)
- [Positive solutions of a scalar linear equation on a half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/pos-of-has-deriv-within-at-eq-mul.md)
- [Michaelis–Menten rate is strictly increasing](../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-strict-mono.md)
- [A barrier on a band below a level](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/le-of-band-deriv-pos.md)
- [The infusion-minus-elimination field in deviation form](../../pharmacokinetics/saturable-michaelis-menten-elimination/sub-mm-rate-eq.md)
- [Lyapunov's direct method, exponential decay of the state](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-decay-bounds-for-trajec/norm-sub-le-of-lyapunov.md)

## Sources

- H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*, Cambridge University Press, 1995, Chapter 1.
