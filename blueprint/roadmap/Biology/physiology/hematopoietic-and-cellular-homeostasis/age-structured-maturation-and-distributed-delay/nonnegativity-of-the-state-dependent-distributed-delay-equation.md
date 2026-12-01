# Nonnegativity of the state-dependent distributed delay equation

For the state-dependent distributed delay equation of the
[McKendrick maturation model with variable ageing rate](mckendrick-maturation-model-with-variable-ageing-rate.md),
with $F$ and $\gamma$ satisfying its hypotheses and under that page's restrictions, let the history satisfy
$\rho(s) \ge 0$ for all $s \le t_0$, and let $x$ be a solution of the initial value problem on an interval
$(-\infty, T)$, $T > t_0$, that is unique given its history. Here, as this page's solution convention, $x$ is continuous
on $(-\infty,T)$, equals $\rho$ on $(-\infty,t_0]$, is continuously differentiable on $(t_0,T)$, and satisfies the displayed
delay equation there with its absolutely convergent delay integral. Then $x(t) \ge 0$ for all $t \in (t_0, T)$. (The source
states the conclusion for all $t > t_0$ and takes existence and uniqueness from the phase-space axioms; this page states
it on the interval of existence.)

## Depends on

- [McKendrick maturation model with variable ageing rate](mckendrick-maturation-model-with-variable-ageing-rate.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md), for the negative-part estimate

## Expansion

The missing proof prerequisite is forward invariance for this history-dependent equation, not only for an ODE with
an independently prescribed nonnegative forcing. A good expansion bounds the negative part $x^- = \max\{-x,0\}$ on each
compact time interval and uses a Gronwall estimate to handle a possible simultaneous zero of $x$ and $\bar x$.
It uses local Lipschitz bounds for $F$ and $\gamma$, nonnegativity of the delay kernel and the fact that the maturation
law has a density. No existence or uniqueness theorem for this history space is asserted here. The source argues by
three cases at $t_0$ ($\rho(t_0) > 0$ with a Gronwall lower bound; $\rho(t_0) = 0$ with $\rho = 0$ almost everywhere for $A$;
$\rho(t_0) = 0$ with $x'(t_0) > 0$). Because the weight on the history shifts for $t > t_0$, the second case does not by
itself give $x \equiv 0$; the proposed negative-part argument does not use that claim.

## Sources

- T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models and state dependent distributed delay differential equations", *Mathematical Biosciences and Engineering* 16(5) (2019), 5419–5450, <https://doi.org/10.3934/mbe.2019270>; publisher PDF read (open access), Section 3: Equations (3.1)–(3.3), the phase space $L_1(A)$ and Proposition 3.1 with its proof (pages 5425–5426).
