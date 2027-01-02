# Annual return matrix of the zero-anomaly recharge oscillator

In the [seasonal nonlinear recharge oscillator for ENSO](seasonal-nonlinear-recharge-oscillator.md),
let $T$ be the Niño-3 sea surface temperature anomaly and $h$ the basin mean anomaly of the
$20^\circ\mathrm C$ isotherm depth. Use the regions and parameter conventions of that model.
Set both noise inputs $\xi_T,\xi_h$ identically to zero before taking the state derivative.
The forcing amplitudes $\sigma_T,\sigma_h$ remain positive. With $t$ in years the equations become

$$
\begin{aligned}
R(t)&=R_0-R_a\sin(2\pi t-\phi),\\
\dot T&=R(t)T+F_1h+bT^2+cT^3,\\
\dot h&=-F_2T-\varepsilon h.
\end{aligned}
$$

Here $R_0,\phi\in\mathbb R$, $R_a,F_1,F_2,\varepsilon>0$, $b\ge0$ and $c\le0$.
The warm-side noise coefficient $B\ge0$ drops out of the equations. As in the seasonal model,
at least one of $B,b,c$ is nonzero.

The zero-anomaly state $T=h=0$ is a solution throughout the year. Its linear perturbation
$z=(\delta T,\delta h)^{\mathsf T}$ satisfies

$$
\dot z=A(t)z,\qquad A(t)=
\begin{pmatrix}R(t)&F_1\\-F_2&-\varepsilon\end{pmatrix}.
$$

Let $U(t,s)$ solve $\partial_t U(t,s)=A(t)U(t,s)$ with $U(s,s)=I_2$. The annual return matrix
$M_s=U(s+1,s)$ satisfies, for every real start time $s$,

$$
M_s=U(s,0)M_0U(s,0)^{-1},\qquad \det M_s=\exp(R_0-\varepsilon).
$$

The two Floquet multipliers, the complex eigenvalues of $M_s$ counted with algebraic
multiplicity, are independent of the starting phase. The determinant gives their product.

## Depends on

- [Seasonal nonlinear recharge oscillator for ENSO](seasonal-nonlinear-recharge-oscillator.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Fundamental matrix of a linear system](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Monodromy matrix and Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)
- [Shift invariance of the principal matrix solution](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Liouville's formula for the principal matrix solution](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Characteristic roots of a real two-dimensional matrix](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md)

## Expansion

Distinguish a change of starting phase from a change of the seasonal amplitude. To determine
both multipliers, specify the trace of the return matrix as well as its determinant.

## Related topics

- [Xie and Jin's coupled modes](modified-zebiak-cane-coupled-modes.md) use a fixed mean state.
  Their discussion of an annually varying basic state is distinct from that calculation.

## Sources

The linearization and annual return identities are derived here. The references give the
model conventions and the comparison with a fixed background.

- J. Vialard et al., [*The El Niño Southern Oscillation (ENSO) Recharge Oscillator Conceptual Model: Achievements and Future Prospects*](https://archimer.ifremer.fr/doc/00933/104441/118460.pdf),
  *Reviews of Geophysics* 63 (2025), e2024RG000843, published version, §3, p. 14, Eqs. (4)–(6) (not read; unverified).
- R. Xie and F.-F. Jin, [*Two Leading ENSO Modes and El Niño Types in the Zebiak–Cane Model*](https://www.osti.gov/servlets/purl/1541844),
  *Journal of Climate* 31 (1 March 2018), §3, pp. 1946–1947, Eq. (2) (not read; unverified),
  and the discussion of seasonality before §3a (not read; unverified).
