# Least kinetic energy at fixed density and momentum

On a circle of length $L>0$ fix a twist $\theta\in\mathbb R$ and a position density $\rho=f^2$, where $f\ge0$ is periodic, $f\in H^1(0,L)$ and $\int_0^L f^2=1$. Here $H^1(0,L)$ consists of the absolutely continuous functions on $[0,L]$ with square-integrable derivative. Use the continuous representative of $f$. The wave boundary condition is $\psi(L)=e^{i\theta}\psi(0)$. For a normalized scalar $H^1$ wave its kinetic energy and mean momentum in the units used here are

$$E(\psi)=\int_0^L |\psi'|^2\,dx,\qquad p(\psi)=\operatorname{Im}\int_0^L\bar\psi\psi'\,dx.$$

A density operator here is a mixture $\Gamma=\sum_j\lambda_j|\psi_j\rangle\langle\psi_j|$ of finitely or countably many normalized twisted $H^1$ waves $\psi_j$, with $\lambda_j\ge0$, $\sum_j\lambda_j=1$ and $\sum_j\lambda_jE(\psi_j)<\infty$; no orthogonality is required. Its density, energy and momentum are $\sum_j\lambda_j|\psi_j|^2$, $\sum_j\lambda_jE(\psi_j)$ and $\sum_j\lambda_jp(\psi_j)$. Let $P(p)$ be the least energy of a pure state with density $\rho$ and momentum $p$, and $M(p)$ the least for a density operator with the same two constraints; a minimizing density operator is one attaining $M(p)$. For a mixture the observables, **including the density**, are averaged; its individual waves need not have density $\rho$. A missing pure state has value $+\infty$. Then $M=P^{**}$, the lower semicontinuous convex envelope in the momentum variable, and every finite value below is attained. Write $E_f=\int_0^L |f'|^2$ and $\alpha_k=\theta+2\pi k$ for $k\in\mathbb Z$.

**Positive nonconstant density.** Put $I=\int_0^L \rho^{-1}\,dx>L^2$. The pure minimum is the lower of the winding-number parabolas:

$$P(p)=E_f+p^2+\min_{k\in\mathbb Z}\frac{(\alpha_k-Lp)^2}{I-L^2}.$$

For each minimizing index $k$, the minimizing wave is unique up to a constant phase. It has modulus $f$ and phase derivative $p+[(\alpha_k-Lp)/(I-L^2)](\rho^{-1}-L)$. Both nearest indices are allowed at a tie.

Set $b_k=(\alpha_k+\pi)/L$, $\delta=\pi L/I$. On each interval $[b_k-\delta,b_k+\delta]$ the mixed minimum is

$$ M(p)=E_f+2b_kp-b_k^2+\pi^2/I.$$

This is the common tangent to the adjacent winding parabolas at the two endpoints. In the open intervals $M<P$; elsewhere $M=P$. Outside the open intervals the minimizing density operator is the pure minimizing projector. On a closed tangent interval put $s(x)=\int_0^x\rho^{-1}$ and

$$\psi_\pm(x)= f(x)\exp\!\left(i b_k x\ \pm i\pi s(x)/I\right),\qquad \lambda=\frac{p-b_k+\delta}{2\delta}.$$

The **only minimizing density operator** there is the mixture of $\psi_-$ and $\psi_+$ with weights $1-\lambda$ and $\lambda$. These scalar waves need not be orthogonal. The mixture has rank two in the interior and rank one at either endpoint.

**Constant density.** Pure momenta are exactly $p_k=\alpha_k/L$ and $P(p_k)=p_k^2$, attained only by the corresponding normalized plane wave up to phase. The mixed minimum linearly interpolates consecutive points $(p_k,p_k^2)$. The minimizing operator at an intermediate momentum is precisely the mixture of the two plane waves with the affine interpolation weights; at a lattice point it is the pure projector.

**Density with a zero.** For every $p$, $M(p)=P(p)=E_f+p^2$. Cut the circle at a zero and use arclength $x$ from the cut. Pure minimizers are $f(x)e^{ipx}$ times an arbitrary constant phase on each connected component of $\{f>0\}$. For mixed minimizers the same formula holds with a constant *unit vector* in a common auxiliary Hilbert space on each component: its coordinates are the weighted ensemble amplitudes. The corresponding density operators, allowing all such vectors, are all the mixed minimizers. Endpoint values at the cut vanish, so the twist imposes no further constraint.

## Depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for $H^1(0,L)$ as absolutely continuous functions.
- [The trace-class ideal and its basis-independent cyclic trace](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md), for density operators.
- [Fenchel biconjugate](fenchel-biconj.md), taken in the momentum variable alone.

## Proof depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Fenchel–Moreau theorem](fenchel-moreau.md)

## Expansion

- The twisted Fourier basis $J^{-1/2}e^{i(\beta+2\pi n)s/J}$ of $L^2(0,J)$ and Parseval's identity for the derivative of a twisted $H^1$ function.
- For positive density, the gauge inequality $E\ge2bp+E_f-b^2+\min_j(\alpha_j-bL)^2/I$ for every density operator with density $\rho$, and its equality cases.
- The pure minimum for positive density, by orthogonal projection in $L^2(\rho\,dx)$.
- For a density with a zero, the bound $|f'|^2\le\sum_j\lambda_j|(e^{-ipx}\psi_j)'|^2$ almost everywhere and its equality case.

## Sources
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=75), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.1)–(2.2) and (2.5), printed pp. 63–64, for wave density, normalization and expectation; §8.1, (8.3)–(8.4), printed pp. 207–208, for the translation and momentum sign convention. The weak-derivative characterization by an absolutely continuous representative is posed as an exercise in Problem 2.31, printed p. 96. The main result is derived here.
