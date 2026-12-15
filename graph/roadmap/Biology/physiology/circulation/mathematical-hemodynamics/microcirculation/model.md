# Mean-shear-stress adaptation model for two parallel vessels

For real parameters
$r_{\min}$, $Q$, $C$, $\bar\tau$ and a conductance–radius function $\kappa$, a model of two
unit-length vessels $i = 1, 2$ between the same two nodes, with radii $r = (r_1, r_2)$, fixes:

- the mean wall shear stress $\tau_i(r) = Q r_i / \bigl(2(\kappa(r_1) + \kappa(r_2))\bigr)$;
- the radius-adaptation vector field $C\,(\tau_i(r) - \bar\tau)(r_i - r_{\min})$;
- the admissible solutions on a set $s$ of times: radii with $r_i(t) \ge r_{\min}$ for $t \in s$
  whose derivative within $s$ equals the vector field;
- the symmetric equilibria: radii $r^* > r_{\min}$ with $\tau_1 = \tau_2 = \bar\tau$ at
  $r_1 = r_2 = r^*$.

The structure accepts arbitrary real parameters and any function $\kappa$, and any set of
times, though solutions are usually taken on an interval; the hypotheses $r_{\min} > 0$,
$\kappa > 0$ on positive radii, $Q > 0$ and $C \ne 0$ belong to
`meanShearStressRadiusAdaptation`. Qi et al. (2024, Materials and Methods, Eqs. 4–5, and
Results) state the model for the parallel network of two unit-length vessels with constant
inflow $Q$, one common target $\bar\tau$, and $r_{\min} = R/2$, where $R$ is the volumetric
radius of an undeformed red blood cell.
