# Fourier transform of area measure on a two-sphere

Fix $R>0$. Let $\sigma_R$ be ordinary surface area measure on $S_R=\{x\in\mathbb R^3:|x|=R\}$, regarded as a measure on $\mathbb R^3$ supported on $S_R$. With Fourier phase $e^{-i\langle x,\xi\rangle}$, its transform is

$$
\widehat{\sigma_R}(\xi)=
\begin{cases}
4\pi R\,\dfrac{\sin(R|\xi|)}{|\xi|},&\xi\ne0,\\[4pt]
4\pi R^2,&\xi=0.
\end{cases}
$$

## Depends on

- [Fourier transform of a complex Borel measure](fourier-transform-of-a-complex-borel-measure.md)
- [Euclidean three-space](../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Unit Sphere](../../not-yet-classified/sphere-restriction-exponent/unit-sphere.md): $S_R$ is the dilation by $R$ of this sphere.
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): with $\Omega$ the open ball of radius $R$, this is ordinary surface area on $S_R$, not a probability measure.

## Proof depends on

- [Change of variables to spherical coordinates](../../real-functions/multivariable-calculus/integral-comp-spherical-symm.md)
- [Band integral of a complex exponential is a sinc kernel](../../control-theory/sampled-data-systems/band-limited-signals-and-sampling/integral-cexp-band-eq-sinc.md)

## Expansion

Attach the $R^2$ scaling of surface area under dilation and its polar-angle formula after rotating the frequency to the polar axis, as used in Driver’s Example 32.19, p. 693.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf), UC San Diego lecture notes, June 9, 2003, §32.5, Example 32.19 and the spherical-coordinate calculation following it, printed p. 693; §9.4, Definition 9.34, p. 217, for the unit-sphere measure.

## Related topics

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)
