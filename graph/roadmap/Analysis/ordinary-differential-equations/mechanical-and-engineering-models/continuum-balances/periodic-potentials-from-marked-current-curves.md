# Periodic potentials from marked current curves

On an oriented circle of known length $L>0$, let $V$ be an unknown continuous real potential. Fix a labeled point $z$. For a positive tilt $F$ and a bounded measurable periodic potential $W$ (including the probes below), impose the following **model and transmission law**: the stationary density $\rho$ integrates to one in ordinary length, $u=e^W\rho$ is periodic and absolutely continuous, and the current $j_W(F)$ is constant with

$$u'=Fu-j_W(F)e^W\quad\text{almost everywhere}.$$

In particular $u$ is continuous across each jump of $W$, not necessarily $\rho$. The diffusivity and the scale relating height to the exponent are both one. Define the measured resistance $R_W(F)=(1-e^{-FL})/j_W(F)$. Choose any two distinct nonzero real heights $h_1,h_2$. At height $h$, raise $V$ by $h$ on the forward arc $[z,z+w)$ of width $w$ and do not change it elsewhere. The data are the two curves

$$D_h(F)=\lim_{w\downarrow0}\frac{R_{V+h\mathbf1_{[z,z+w)}}(F)-R_V(F)}{w},\qquad h=h_1,h_2,$$

known exactly on any nonempty open interval of positive tilts. This is a derivative in **width at fixed height**, not in barrier height. No stationary density is measured.

These two curves determine the whole labeled $V$ up to one additive constant. Each curve is the finite Laplace transform of a continuous function $K_h$ on $[0,L]$, and it determines $K_h$ uniquely. For each separation $s$ solve the two real linear equations

$$K_h(s)=(e^h-1)A(s)+(e^{-h}-1)B(s),\qquad h=h_1,h_2.$$

The exact range conditions after inversion are $A,B>0$, $B(0)=B(L)=1$, and $A(s)B(L-s)=1$ for every $s\in[0,L]$. Then

$$V(z+s)-V(z)=\log B(s).$$

If the unmarked resistance is also supplied, it has to equal the forward curve of this reconstructed profile. Without marking, distinct smooth potentials not related by translation or an additive constant can give the same current at every tilt. One marked height $h\ne0$ already determines $V$ up to an additive constant when the function $s\mapsto V(z+s)+V(z-s)-2V(z)$ is not identically equal to $h$ on any open subinterval of $[0,L]$; for each fixed continuous potential at most countably many nonzero heights fail this condition.

## Depends on

- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md): all transforms here are with respect to the separation in space, not time. For a continuous $K$ on $[0,L]$ write $\mathcal L K(F)=\int_0^L e^{-Fs}K(s)ds$; extend the integrand by zero outside that interval. Endpoint values of its *continuous representative* are recovered by limits from the interior, not from masses at those endpoints.
- [Overdamped Smoluchowski equation in a periodic potential](../../../../Biology/biophysics/brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md): the drift-diffusion model whose stationary state the statement uses, here with diffusivity one.
- [Tilted Potential](../../../../Biology/biophysics/brownian-ratchets-and-molecular-motors/tilted-potential.md): the periodic potential tilted by the constant force $F$.
- [Probability Current](../../../../Biology/biophysics/brownian-ratchets-and-molecular-motors/probability-current.md): the probability current $j_W(F)$.
- [Current identities and stationary drift in a periodic potential](../../../../Biology/biophysics/brownian-ratchets-and-molecular-motors/current-eq.md): the current of a periodic stationary state is constant.

## Proof depends on

- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md): the one-dimensional stationary balance behind the constant current.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): uniqueness of the continuous kernel $K_h$.
- [Identity theorem for agreement on a sequence](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): the finite Laplace transform is entire, so its values on an open tilt interval determine it.
- [Stratonovich steady velocity in a tilted periodic potential](../../../../Biology/biophysics/stratonovich-steady-velocity.md): for a $C^2$ potential, $R_W$ is the denominator of the Stratonovich current. The marked probes $V+h\mathbf 1_{[z,z+w)}$ are discontinuous and lie outside that smooth setting, which is why the statement imposes the transmission law as a model hypothesis.

## Expansion

A good expansion links:

- the stationary solution of the transmission law for a bounded measurable periodic $W$ and positive $F$, with $R_W(F)=\int_0^L e^{-Fs}C_W(s)\,ds$, where $C_W(s)=\int_0^L e^{W(x+s)-W(x)}\,dx$;
- the width derivative of $R$ at a marked arc: $D_h=\mathcal L K_h$ with $K_h(s)=(e^h-1)e^{V(z)-V(z-s)}+(e^{-h}-1)e^{V(z+s)-V(z)}$;
- uniqueness of a continuous kernel on $[0,L]$ given its finite Laplace transform on an open interval;
- invariance of $C_V$ under the reflection $V(x)\mapsto-V(-x)$, and the two-harmonic example on a circle of length $2\pi$;
- the single-height reconstruction of $V$ from $K_h(s)$ and $K_h(L-s)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for ordinary diffusive flux and source-free conservation. The positive tilt and the transmission law for a marked potential are model hypotheses here. The main result is derived here.
