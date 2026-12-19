# Fourier factorization of the free Schrödinger propagator

**Lemma (Teschl, §7.4, (7.43), p. 200).** Let $n$ be a positive integer and $t\in\mathbb R\setminus\{0\}$. Equip $\mathbb R^n$ with Lebesgue measure, the standard Euclidean norm $|\cdot|$, and the standard dot product $\cdot$. For an integrable function $g$, use the Fourier transform convention

$$
\widehat g(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-iy\cdot\xi}g(y)\,dy,\qquad \xi\in\mathbb R^n,
$$

where $y\in\mathbb R^n$ is the integration variable. Use the unitary extension of this transform on $L^2(\mathbb R^n;\mathbb C)$. For $\Delta=\sum_{j=1}^n\partial_{x_j}^2$, define the free evolution $e^{it\Delta}$ on $L^2(\mathbb R^n;\mathbb C)$ by the Fourier multiplier

$$
\widehat{e^{it\Delta}f}(\xi)=e^{-it|\xi|^2}\widehat f(\xi).
$$

If $f\in L^1(\mathbb R^n;\mathbb C)\cap L^2(\mathbb R^n;\mathbb C)$, set $g_t(y)=e^{i|y|^2/(4t)}f(y)$. Then for almost every $x\in\mathbb R^n$,

$$
(e^{it\Delta}f)(x)=(2it)^{-n/2}e^{i|x|^2/(4t)}\widehat{g_t}\!\left(\frac{x}{2t}\right).
$$

The power $z^{-n/2}$ uses the principal branch on $\operatorname{Re}z>0$, positive for positive real $z$. With $\operatorname{sgn}(t)=t/|t|$, its boundary value is

$$
(2it)^{-n/2}=\lim_{\varepsilon\downarrow 0}(2(\varepsilon+it))^{-n/2}=(2|t|)^{-n/2}e^{-i\,\operatorname{sgn}(t)\,n\pi/4}.
$$

## Depends on

- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): Lebesgue measure on $\mathbb R^n$.

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](free-schrodinger-propagator-dispersive-decay.md): supplies the integral kernel formula (7.41).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=211), §7.3, (7.28)–(7.29), p. 197, for the Laplacian convention; §7.4, (7.38), p. 199, for the Fourier multiplier; (7.39)–(7.41), pp. 199–200, for the regularization and kernel convention; and (7.43), p. 200, for the factorization.
