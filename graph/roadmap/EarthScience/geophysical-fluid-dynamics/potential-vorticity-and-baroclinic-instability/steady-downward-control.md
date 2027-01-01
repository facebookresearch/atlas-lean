# Downward control of steady residual upwelling

In a steady extratropical atmosphere, the forcing that determines residual vertical motion is integrated upward from the level of interest. Compare the [streamfunction diagnosis](residual-streamfunction-elliptic-equation.md) for a flow that can still be accelerating.

Use the spherical quasi-geostrophic model with latitude $\varphi$ in an open interval strictly inside either $(0,\pi/2)$ or $(-\pi/2,0)$. Let $a>0$ be planetary radius, $\Omega>0$ angular speed, $f(\varphi)=2\Omega\sin\varphi$ and $z$ log-pressure height, increasing upwards. For scale height $H>0$ set $r(z)=e^{-z/H}$.

Write $V^*$ for the northward residual velocity and $W^*$ for its counterpart along $z$, both averaged over longitude. Prescribe the zonal acceleration $G$ due to waves, with no additional mean drag. Assume stationarity and neglect advection of relative angular momentum in comparison with the planetary contribution. Require zonal momentum balance and mass continuity in the form

$$
-f V^*=G,\qquad
\frac{\partial_\varphi(V^*\cos\varphi)}{a\cos\varphi}
+\frac{\partial_z(r W^*)}{r}=0.
$$

Take $G,V^*,W^*$ of class $C^1$ for all $z$ above some finite lower level. Require $r W^*\to0$ as $z\to\infty$. For each fixed $z$ assume both integrals

$$
\int_z^\infty r(s)G(\varphi,s)\,ds,\qquad
\int_z^\infty r(s)\partial_\varphi G(\varphi,s)\,ds
$$

converge absolutely, with convergence uniform on every closed latitude interval inside the domain.

Then at each such level

$$
W^*(\varphi,z)=-\frac{1}{a\,r(z)\cos\varphi}\,
\partial_\varphi\!\left[
\frac{\cos\varphi}{f(\varphi)}
\int_z^\infty r(s)G(\varphi,s)\,ds\right].
$$

## Depends on

None.

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md) for $I_Z(\varphi)=(\cos\varphi/f(\varphi))\int_z^Z r(s)G(\varphi,s)\,ds$ at finite $Z>z$.
- [Interchange of limits and derivatives at interior points](../../../Analysis/real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md) to identify $\partial_\varphi\lim_{n\to\infty} I_{z+n}$ with $\lim_{n\to\infty}\partial_\varphi I_{z+n}$ for positive integers $n$.

## Sources

- P. H. Haynes, C. J. Marks, M. E. McIntyre, T. G. Shepherd and K. P. Shine, [*On the “Downward Control” of Extratropical Diabatic Circulations by Eddy-Induced Mean Zonal Forces*](https://www.damtp.cam.ac.uk/user/mem2/haynes-downward-control-jas91.pdf), J. Atmos. Sci. 48 (1991), §2, pp. 654–655, (2.1)–(2.7). The formula uses the constant-latitude approximation (2.7), not the curved paths of (2.6). The convergence assumptions specify a classical setting for the latitude derivative.
- P. Haynes, [*Stratospheric Dynamics*](https://www.damtp.cam.ac.uk/user/phh1/papers/annrev.pdf), Annu. Rev. Fluid Mech. 37 (2005), §3.1, pp. 274–276, (3.1)–(3.4) and the steady limit discussed before (3.6), for the drag-free momentum budget and upper boundary. The radius factor follows the 1991 paper.
