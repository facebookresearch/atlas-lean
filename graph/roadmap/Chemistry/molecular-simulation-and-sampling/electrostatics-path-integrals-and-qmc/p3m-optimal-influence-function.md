# Optimal Influence Function of the P3M Method

For particle-particle particle-mesh Ewald with a fixed charge assignment function and differentiation scheme, the position-averaged mean-square error of the mesh forces is a quadratic functional of the lattice Green function. This functional has an explicit unique minimizer, the optimal influence function, and its minimum gives an analytic error estimate.

Consider a cubic periodic cell of side $L$ and volume $V=L^3$ with a cubic mesh of $K^3$ points and spacing $h=L/K$, and an Ewald splitting parameter $\alpha>0$. For $k$ in the mesh Brillouin zone $\mathcal{B}=\{(2\pi/L)n:n\in\mathbb{Z}^3,\ -K/2\le n_\beta<K/2\}$ and $m\in\mathbb{Z}^3$, write $k_m=k+(2\pi/h)m$ for the aliases of $k$. Let $\widehat U$ be the Fourier transform of the charge assignment function, normalized so that $\widehat U(0)=1$, and let $\widetilde D(k)\in\mathbb{C}^3$ be the Fourier symbol of the mesh differentiation operator (for example $\widetilde D(k)=\mathrm{i}k$ for spectral differentiation). The reference force between two unit charges is the reciprocal Ewald pair force, with Fourier transform

$$
\widehat R(k)=-\mathrm{i}k\,\frac{4\pi}{|k|^2}e^{-|k|^2/(4\alpha^2)}\qquad(k\ne0).
$$

For a lattice Green function (influence function) $G:\mathcal{B}\to\mathbb{C}$, the Hockney-Eastwood error functional $Q[G]$ is the mean-square deviation of the mesh force from the reference force, averaged over the position of the source charge within a mesh cell and over the relative position of the target in the cell. Up to a positive normalization constant depending only on $L$ and $h$, it equals

$$
Q[G]=\sum_{k\in\mathcal{B}\setminus\{0\}}\Bigl(|G(k)|^2|\widetilde D(k)|^2\Bigl(\sum_m\widehat U(k_m)^2\Bigr)^2-2\operatorname{Re}\Bigl[G(k)\,\widetilde D(k)\cdot\sum_m\widehat U(k_m)^2\,\overline{\widehat R(k_m)}\Bigr]+\sum_m|\widehat R(k_m)|^2\Bigr),
$$

assuming the alias sums converge absolutely and $\widehat U$ is real.

**Theorem.** (a) $Q$ is a nonnegative quadratic functional of $G$ that decouples over $k\in\mathcal{B}$.

(b) On the set of $k$ with $\widetilde D(k)\ne0$ and $\sum_m\widehat U(k_m)^2\ne0$, $Q$ has the unique minimizer

$$
G_{\mathrm{opt}}(k)=\frac{\overline{\widetilde D(k)}\cdot\sum_m\widehat U(k_m)^2\,\widehat R(k_m)}{|\widetilde D(k)|^2\bigl(\sum_m\widehat U(k_m)^2\bigr)^2}.
$$

(c) The minimal error is

$$
Q[G_{\mathrm{opt}}]=\sum_{k\in\mathcal{B}\setminus\{0\}}\Bigl(\sum_m|\widehat R(k_m)|^2-\frac{\bigl|\widetilde D(k)\cdot\sum_m\widehat U(k_m)^2\,\overline{\widehat R(k_m)}\bigr|^2}{|\widetilde D(k)|^2\bigl(\sum_m\widehat U(k_m)^2\bigr)^2}\Bigr)\ge0,
$$

which gives an explicit root-mean-square force error estimate as a function of $\alpha$, $h$ and the assignment order.

## Context

The P3M method and its optimized influence function remain the most accurate of the particle-mesh Ewald variants. The minimal-error formula supplies a priori parameter tuning without trial runs.

## Depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Proof depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Expansion

The mesh force between two charges is a convolution of assignment, lattice Green function, differentiation and back-interpolation. Averaging its squared deviation from $R$ over the continuous source position within a cell makes the cross terms between distinct aliases vanish, by orthogonality of $e^{\mathrm{i}(k_m-k_{m'})\cdot x}$ over the cell. Parseval's identity then gives the stated sum over the Brillouin zone. For each fixed $k$, the summand is a real quadratic $a|z|^2-2\operatorname{Re}(z\bar b)+c$ in $z=G(k)$ with $a>0$, minimized uniquely at $z=b/a$ with minimum $c-|b|^2/a\ge0$, where nonnegativity follows from Cauchy-Schwarz over the alias index. Prerequisites: the Ewald reciprocal pair force, Fourier analysis of sampling and aliasing on periodic meshes, Parseval's identity, and the explicit Fourier transforms of the standard charge assignment functions.

## Sources

- R. W. Hockney, J. W. Eastwood, Computer Simulation Using Particles, CRC Press (1988). [doi:10.1201/9781439822050](https://doi.org/10.1201/9781439822050)
- M. Deserno, C. Holm, How to mesh up Ewald sums. I. A theoretical and numerical comparison of various particle mesh routines, J. Chem. Phys. 109 (1998) 7678-7693. [doi:10.1063/1.477414](https://doi.org/10.1063/1.477414)
