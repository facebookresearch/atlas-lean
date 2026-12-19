# Szabo-Schulten-Schulten theorem: diffusion-controlled reaction kinetics characterized by mean first passage times

Mean first passage times of diffusion in a potential, obtained from the backward Smoluchowski equation, give explicit formulas for reaction times and relate them to diffusion-controlled rate constants such as the Debye rate.

Let a particle diffuse on $[a,b]$ with diffusion coefficient $D>0$ in a smooth potential $U$, with reflection at $a$ and absorption at $b$, and $\beta=1/(k_BT)$. Its mean first passage time $\tau(x)$ solves $De^{\beta U}\bigl(e^{-\beta U}\tau'\bigr)'=-1$ with $\tau'(a)=0$, $\tau(b)=0$. For a spherically symmetric pair with interaction $U(r)$, absorbing at contact radius $R$ and enclosed in a large reflecting sphere of volume $V$, let $\bar\tau_V$ be the mean first passage time averaged over the equilibrium initial distribution.

**Theorem (Szabo, Schulten and Schulten, 1980).** Under the hypotheses above, the one-dimensional mean first passage time is given by the formula below, and for the three-dimensional pair, as $V\to\infty$, $\bar\tau_V=V/k_{\mathrm{D}}\,(1+o(1))$ with $k_{\mathrm{D}}$ the Debye rate constant:

$$
\tau(x)=\frac1D\int_x^{b}e^{\beta U(y)}\int_a^{y}e^{-\beta U(z)}\,dz\,dy,\qquad k_{\mathrm D}=4\pi D\Bigl(\int_R^{\infty}\frac{e^{\beta U(r)}}{r^{2}}\,dr\Bigr)^{-1}.
$$

The relation $\bar\tau_V\sim V/k_{\mathrm D}$ identifies the phenomenological rate constant with the inverse equilibrium-averaged mean reaction time at low concentration, assuming $U(r)\to0$ fast enough that the Debye integral converges.

## Depends on

None.

## Proof depends on

- [Steady radial current with an interaction potential](../../../../Biology/biophysics/diffusion-limited-rate/current-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Smoluchowski equation with potential and its adjoint (backward) operator.
2. Mean first passage time boundary value problem and its explicit solution in one dimension.
3. Radial problem and equilibrium-averaged mean reaction time.
4. Large-volume asymptotics and identification with the steady-state Debye rate.

## Sources

- [A. Szabo, K. Schulten and Z. Schulten, *First passage time approach to diffusion controlled reactions*, Journal of Chemical Physics 72 (1980), 4350-4357.](https://doi.org/10.1063/1.439715)
