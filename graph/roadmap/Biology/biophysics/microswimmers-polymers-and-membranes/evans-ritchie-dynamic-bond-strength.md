# Evans-Ritchie dynamic strength of adhesion bonds

For a bond with Bell off-rate $k_0e^{f/f_\beta}$ loaded at constant rate $r$, the rupture-force density is explicit and, when $r>k_0f_\beta$, peaks at $f^*=f_\beta\ln(r/(k_0f_\beta))$, linear in the logarithm of loading rate.

Let a single bond rupture without rebinding at the force-dependent rate $k(f)=k_0e^{f/f_\beta}$, with $k_0>0$ and $f_\beta=k_BT/x_b>0$, and let the force increase linearly, $f(t)=rt$ with loading rate $r>0$. Let $S(f)$ be the probability that the bond survives until the force reaches $f$, and $p(f)=-S'(f)$ the rupture-force density on $[0,\infty)$.

**Theorem (Bell, 1978; Evans and Ritchie, 1997).** Under the hypotheses above

$$
p(f)=\frac{k_0}{r}\exp\Bigl(\frac{f}{f_\beta}-\frac{k_0f_\beta}{r}\bigl(e^{f/f_\beta}-1\bigr)\Bigr),\qquad f\ge0 .
$$

If $r>k_0f_\beta$, the density has a unique maximum at $f^*=f_\beta\ln\bigl(r/(k_0f_\beta)\bigr)>0$; if $r\le k_0f_\beta$, it is strictly decreasing and its maximum is at $f=0$.

## Depends on

None.

## Proof depends on

- [Overdamped Kramers escape rate](../protein-folding-energy-landscapes/overdamped-kramers-escape-rate.md)
- [Phase line of a scalar autonomous equation](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/invariant-regions-of-autonomous-systems/phase-line-of-a-scalar-autonomous-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bell's force-dependent dissociation rate and the survival equation for a single bond under time-dependent force
2. Change of variables from time to force under constant loading rate and the explicit rupture-force density
3. Location of the density's maximum and its logarithmic dependence on loading rate

## Sources

- [E. Evans and K. Ritchie, *Dynamic strength of molecular adhesion bonds*, Biophys. J. 72 (1997), 1541-1555](https://doi.org/10.1016/S0006-3495(97)78802-7)
- [G. I. Bell, *Models for the specific adhesion of cells to cells*, Science 200 (1978), 618-627](https://doi.org/10.1126/science.347575)
