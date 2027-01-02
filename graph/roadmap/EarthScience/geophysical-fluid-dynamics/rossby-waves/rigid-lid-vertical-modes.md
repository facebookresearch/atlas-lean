# Rigid-lid vertical modes of Rossby waves

Consider a resting, uniformly stratified ocean with depth $H>0$, constant buoyancy frequency
$N_0>0$ and gravitational acceleration $g>0$. Measure height $z$ from the flat bed. In the
rigid-lid approximation, take the vertical factor $P$ of the quasi-geostrophic streamfunction
with zero slope at both boundaries. The vertical mode problem for a real parameter $\lambda$ is

$$
P''+\lambda P=0 \quad (0<z<H), \qquad P'(0)=P'(H)=0,
$$

where $P\in C^2([0,H];\mathbb R)$ is not identically zero and endpoint derivatives are one-sided.
For a finite equivalent depth $h>0$ the parameter is $\lambda=N_0^2/(gh)$.

The complete list of eigenpairs, with $A$ any nonzero real amplitude, is

$$
\lambda_n=\left(\frac{n\pi}{H}\right)^2,\qquad
P_n(z)=A\cos\!\left(\frac{n\pi z}{H}\right),\qquad n=0,1,2,\ldots .
$$

The depth-independent mode $n=0$ has no finite equivalent depth. The baroclinic modes
$n\ge 1$ have equivalent depths $h_n=N_0^2/(g\lambda_n)$, with $h_1=N_0^2H^2/(g\pi^2)$.

## Depends on

- [Continuous quasi-geostrophic potential vorticity](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Buoyancy frequency of a linear density profile](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md)
- [Neumann endpoint conditions and eigenfunctions](../../../Analysis/harmonic-analysis/fourier-series/endpoint-eigenfunctions/endpoint-eigenfunctions.md)

## Proof depends on

- [Neumann eigenspaces on the interval from zero to π](../../../Analysis/harmonic-analysis/fourier-series/endpoint-eigenfunctions/neumann-eigenspaces.md)
- [Chain rule for functions of one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- [P. H. Haynes, *Fluid Dynamics of Climate (PHH part)*, University of Cambridge, 27 November 2020 (§10.2, pp. 13–14, (10.3), the rigid-lid condition and the first baroclinic depth)][haynes2020climate].
- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, version 6.12, 11 December 2026 (§4.1.2, Example 4.1.4, pp. 191–192; §4.6.3, pp. 238–239, the Neumann spectrum for arbitrary interval length)][lebl2026diffyqs].

[haynes2020climate]: https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf#page=13
[lebl2026diffyqs]: https://www.jirka.org/diffyqs/diffyqs.pdf#page=238
