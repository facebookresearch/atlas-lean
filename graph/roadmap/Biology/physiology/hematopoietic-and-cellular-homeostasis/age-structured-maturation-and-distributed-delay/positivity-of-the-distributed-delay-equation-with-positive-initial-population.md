# Positivity of the distributed delay equation with positive initial population

For the state-dependent distributed delay equation of the
[McKendrick maturation model with variable ageing rate](mckendrick-maturation-model-with-variable-ageing-rate.md),
let $F$ and $\gamma$ satisfy its hypotheses, including $\gamma(x)<\gamma_{\max}$, and use that model's restrictions.
Let the history satisfy $\rho(s)\ge0$ for all $s\le t_0$ and $\rho(t_0)>0$.
Fix a finite real $T>t_0$. Suppose $x$ is a solution on $(-\infty,T)$: it is continuous there, equals $\rho$ for $t\le t_0$,
is continuously differentiable for $t_0<t<T$, and satisfies the delay equation with an absolutely convergent integral.
Then, for every $t\in(t_0,T)$,

$$x(t)\ge \rho(t_0)\exp\bigl(-\gamma_{\max}(t-t_0)\bigr)>0.$$

This is the positive-initial-population case of Proposition 3.1. No assertion for $\rho(t_0)=0$ is included.

## Depends on

- [McKendrick maturation model with variable ageing rate](mckendrick-maturation-model-with-variable-ageing-rate.md)

## Proof depends on


- [Comparison with a strict barrier on an interval](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/le-of-lt-on-eq.md)
- [Derivative bound at a positive mature population](delay-positive-state-derivative-bound.md)

## Proof in the source

Case 1 of Proposition 3.1 gives the displayed exponential lower bound from the differential inequality
$\dot x(t)\ge-\gamma_{\max}x(t)$ while $x(t)>0$. Only this case is stated; the zero-initial-population cases are not adopted.

## Sources

- T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models and state dependent distributed delay differential equations", *Mathematical Biosciences and Engineering* 16(5) (2019), 5419–5450, <https://doi.org/10.3934/mbe.2019270>; published version, Section 3: Equations (3.1)–(3.3) and Case 1 in the proof of Proposition 3.1 (pages 5425–5426).
