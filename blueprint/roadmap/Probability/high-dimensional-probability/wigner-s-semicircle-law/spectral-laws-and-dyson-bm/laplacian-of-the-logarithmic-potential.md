# The logarithmic potential recovers its measure

The distributional Laplacian of the logarithmic potential of a planar probability measure is `$-2\pi$` times the measure.

For a probability measure `$\mu$` on `$\mathbb{C}$` satisfying `$\int_{\mathbb{C}} \log(1 + |w|)\, d\mu(w) < \infty$`, with logarithmic potential `$U_\mu$`, one has, in the sense of distributions on `$\mathbb{C}$`,

$$
\Delta U_\mu = -2\pi \mu, \qquad \text{that is,} \qquad \mu = -\frac{1}{2\pi} \Delta U_\mu .
$$

The extended-valued potential is finite planar-Lebesgue-almost everywhere. Its real representative $u_\mu$, equal to $U_\mu$ at finite values and zero at infinite values, is locally integrable with respect to planar Lebesgue measure. Explicitly, the distributional identities mean that for every smooth compactly supported real-valued test function $\varphi$ on $\mathbb{C}$,

$$
\int_{\mathbb{C}} u_\mu(z)\,\Delta\varphi(z)\,dz
= -2\pi\int_{\mathbb{C}}\varphi(w)\,d\mu(w),
\qquad
\int_{\mathbb{C}}\varphi(w)\,d\mu(w)
= -\frac{1}{2\pi}\int_{\mathbb{C}}u_\mu(z)\,\Delta\varphi(z)\,dz .
$$

In particular, two such measures with the same logarithmic potential almost everywhere are equal.

## Expansion

Statement prerequisites:

- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

Proof prerequisites:

- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

## Sources

- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [Project Euclid](https://doi.org/10.1214/11-PS183), Section 4.1, Equation (4.5) and Lemma 4.1.
