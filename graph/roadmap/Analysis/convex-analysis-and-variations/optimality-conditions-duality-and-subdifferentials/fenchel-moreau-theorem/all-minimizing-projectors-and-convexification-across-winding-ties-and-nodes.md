# All minimizing projectors and convexification across winding ties and nodes

Let $L>0$, $\theta\in\mathbb R$ and $\rho=f^2$, with $f\ge 0$ real, periodic and in $H^1(0,L)$, and $\int_0^L\rho\,dx=1$. Use the absolutely continuous representative with square-integrable derivative. Zeros of $f$ are allowed. A wave is a complex $H^1$ function satisfying $\psi(L)=e^{i\theta}\psi(0)$ and $\int_0^L|\psi|^2\,dx=1$. Write $\Pi_\psi$ for its rank-one orthogonal projector in $L^2(0,L)$ and set

$$
E(\psi)=\int_0^L|\psi'|^2\,dx,\qquad
p(\psi)=\operatorname{Im}\int_0^L\overline\psi\,\psi'\,dx,\qquad
E_f=\int_0^L|f'|^2\,dx.
$$

Consider density operators $\Gamma=\sum_j\lambda_j\Pi_{\psi_j}$ with finitely or countably many waves, not necessarily orthogonal, $\lambda_j\ge 0$, $\sum_j\lambda_j=1$ and $\sum_j\lambda_j E(\psi_j)<\infty$. Fix only the mean momentum $p\in\mathbb R$, not the current profile. The constraints are

$$
\sum_j\lambda_j|\psi_j|^2=\rho,\qquad \sum_j\lambda_j p(\psi_j)=p,
$$

not separate constraints on the individual waves. Let $M(p)$ be the least ensemble energy $\sum_j\lambda_j E(\psi_j)$ and $P(p)$ the least energy for one wave with these constraints, with $P(p)=+\infty$ if there is no such wave.

Then $M=P^{**}$, the lower semicontinuous convex envelope in the momentum variable alone. Every finite minimum is attained. Write $\alpha_k=\theta+2\pi k$ for $k\in\mathbb Z$.

**Positive nonconstant density.** Put $s(x)=\int_0^x\frac{du}{\rho(u)}$ and $I=s(L)>L^2$. Then

$$
P(p)=E_f+p^2+\min_{k\in\mathbb Z}\frac{(\alpha_k-Lp)^2}{I-L^2}.
$$

Set $b_k=(\alpha_k+\pi)/L$ and $\delta=\pi L/I$. On $[b_k-\delta,b_k+\delta]$ the mixed minimum is the common tangent to the two adjacent winding parabolas:

$$
M(p)=E_f+2b_kp-b_k^2+\frac{\pi^2}{I}.
$$

The unique minimizing operator there is

$$
\begin{aligned}
\Gamma&=(1-\lambda)\Pi_{\psi_-}+\lambda\Pi_{\psi_+},\qquad
\lambda=\frac{p-b_k+\delta}{2\delta},\\
\psi_\pm(x)&=f(x)\exp\!\left(ib_kx\pm i\pi s(x)/I\right).
\end{aligned}
$$

The waves need not be orthogonal. In the interior the operator has rank two and $M(p) < P(p)$. At either endpoint one weight vanishes and the rank is one. Outside the open intervals, including the endpoints, $M(p)=P(p)$ and the unique minimizing operator is the pure minimizing projector. At a tie the two nearest winding indices both minimize the pure energy.

**Constant density.** Here $\rho=1/L$. The only pure momenta are $p_k=\alpha_k/L$, with $P(p_k)=p_k^2$ and unique minimizing wave $L^{-1/2}e^{ip_kx}$ up to phase. For $p\in[p_k,p_{k+1}]$ put $w=(p-p_k)/(p_{k+1}-p_k)$. Then $M(p)=(1-w)p_k^2+wp_{k+1}^2$. The only minimizing operator mixes the corresponding plane-wave projectors with weights $1-w,w$, giving the pure projector at a lattice point.

**Density with a zero.** For every $p$, $M(p)=P(p)=E_f+p^2$. Cut the circle at any zero, using arclength $x$ from the cut and the twisted extension of the waves to change coordinates. On each connected component $J$ of $\{f>0\}$, all minimizing weighted amplitudes have the form

$$
\bigl(\sqrt{\lambda_j}\psi_j(x)\bigr)_j=f(x)e^{ipx}v_J,
$$

and vanish on the zero set. The $v_J$ are arbitrary unit vectors in one common complex square-summable sequence space, chosen independently on different components. Conversely every such choice gives a minimizing operator: take the squared $L^2$ norms of the coordinates as weights and normalize each nonzero coordinate. Pure minimizers use a scalar of modulus one on each component. Both traces at the cut vanish, so there is no further phase condition there.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md) and [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for the waves and the amplitude vectors.
- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md) and [The trace-class ideal and its cyclic trace](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md) for the density operators.
- [Fenchel biconjugate](fenchel-biconj.md) of the extended real function $P$ on $\mathbb R$.

## Proof depends on

- [Twisted windings and an ensemble gauge bound at prescribed density](twisted-windings-and-an-ensemble-gauge-bound-at-prescribed-density.md) for positive density, including the equality cases.
- [Derivative of the norm along a curve](../../../hilbert-spaces/derivatives-of-the-norm/norm-3.md) on the positive components and [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md) for constancy and gluing at the zeros.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) for countable sums of energies.
- [The biconjugate lies below the function](biconj-le.md) and [Fenchel–Moreau theorem](fenchel-moreau.md) for the envelope comparison.

## Expansion

Determine the weights and rank at a tie without assuming orthogonality of the scalar waves. Distinguish uniqueness of an operator from uniqueness of its ensemble. At zeros, justify gluing across countably many components without choosing a global phase. Identify the envelope using affine lower bounds and chords between attainable pure states.

## Sources

The minimizers and convex envelope are derived here. For conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=75), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.1)–(2.2) and (2.5), pp. 63–64, for density, normalization and expectation; Problem 2.31, p. 96, for the absolutely continuous representative; §8.1, (8.3)–(8.4), pp. 207–208, for translation and the sign of momentum (not read; unverified).
