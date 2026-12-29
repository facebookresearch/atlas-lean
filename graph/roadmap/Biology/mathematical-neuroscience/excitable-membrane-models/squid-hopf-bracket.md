# A narrow bracket for the first squid Hopf candidate

Let $V$ be the depolarization from rest in mV. For the squid Hodgkin–Huxley equilibrium at
voltage $V$, write $I_\infty(V)$ for the applied current in µA/cm². Use the leak reversal
potential that gives $I_\infty(0)=0$. Write

$$
\chi_V(z)=z^4+p_1(V)z^3+p_2(V)z^2+p_3(V)z+p_4(V)
$$

for the characteristic polynomial of the Jacobian there, and put
$\Delta_3=p_1p_2p_3-p_3^2-p_1^2p_4$.

On $0\le V\le 6$ all four coefficients $p_j(V)$ are positive and
$\Delta_3'(V)<-1/2$. There is exactly one zero $V_H$ of $\Delta_3$ in this interval.
It satisfies

$$
5.34585639<V_H<5.34585640,\qquad
9.77966<I_\infty(V_H)<9.77967.
$$

## Depends on

- [Squid steady-state current–voltage relation](../hodgkin-huxley-equilibria-under-an-applied-curre/iss.md)
- [Leak reversal potential fixed by rest](../hodgkin-huxley-model/squid-el.md)
- [Point of the equilibrium branch](../hodgkin-huxley-equilibria-under-an-applied-curre/eq-point.md)
- [Jacobian of the field](../hodgkin-huxley-model/jac.md)
- [Arrowhead entries along the equilibrium branch](../hodgkin-huxley-equilibria-under-an-applied-curre/arrow-at.md)
- [Characteristic quartic](../hodgkin-huxley-equilibria-under-an-applied-curre/char-q.md)
- [Third Hurwitz determinant](../hodgkin-huxley-equilibria-under-an-applied-curre/hdet.md)

## Proof depends on

- [The steady-state current vanishes at rest](../hodgkin-huxley-model/steady-current-squid-zero.md)
- [The characteristic quartic equals the determinant](../hodgkin-huxley-equilibria-under-an-applied-curre/det-eq-char-q.md)
- [Continuity of the third Hurwitz determinant](../hodgkin-huxley-equilibria-under-an-applied-curre/continuous-arrow-at.md)
- [Taylor enclosure of the exponential](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exp-interval.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Unique root of a decreasing function](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exists-unique-root-of-strict-anti-on.md)

## Expansion

Separate the uniform coefficient and derivative bounds on $[0,6]$ from the two endpoint sign
checks and the enclosure of the current on the voltage bracket.

## Sources

- ATLAS, `Domains.Biology.Biophysics.HodgkinHuxleyCurrent`, definitions `Iss`, `arrowAt`,
  `Arrow.charQ` and `Arrow.hdet`, for the model and polynomial conventions. The bounds and
  root isolation are derived here.
