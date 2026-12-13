# Peak spatial attenuation in a two-layer periodic string

Repeat two homogeneous string segments in space, with lengths $\ell_j>0$, wave speeds $c_j>0$ and tensions $p_j>0$ for $j=1,2$. On each segment $u_{tt}=c_j^2u_{xx}$; displacement $u$ and traction $p_j u_x$ are continuous across every join. Set $\tau_j=\ell_j/c_j$ (travel time) and $Z_j=p_j/c_j$ (impedance). At positive angular frequency $\omega$, let $M(\omega)$ advance the spatial state of a time-harmonic solution through one full cell. Write $\gamma(\omega)=\log\rho(M(\omega))$ for the attenuation exponent **per cell**, where $\rho$ denotes spectral radius. In a stop band, the smaller multiplier has modulus $e^{-\gamma}$; a stop band here means $\gamma>0$.

For every frequency,

$$
 0\le\gamma(\omega)\le |\log(Z_1/Z_2)|.
$$

If the impedances match, $\gamma$ is identically zero. Otherwise the upper bound holds with equality exactly when both $\omega\tau_1$ and $\omega\tau_2$ are odd multiples of $\pi/2$. For irrational $\tau_2/\tau_1$ the supremum equals the displayed bound but is never attained. For a rational ratio $p/q$ in lowest terms the maximum equals the bound if $p,q$ are both odd, and is strictly smaller otherwise.

In particular, for equal travel times $\tau_1=\tau_2=\tau$ and unequal impedances, put $\phi=\arcsin(2\sqrt{Z_1Z_2}/(Z_1+Z_2))$. The positive-frequency stop bands are precisely

$$
 \left(\frac{k\pi+\phi}{\tau},\frac{(k+1)\pi-\phi}{\tau}\right),\qquad k=0,1,2,\dots.
$$

The endpoints have zero exponential attenuation; no boundedness assertion for a repeated multiplier is needed.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): here the independent variable for monodromy is position, and the multipliers are eigenvalues of the cell transfer matrix. The matrices on the two open segments are propagated separately, with matching at the join.
- [Spectral radius formula in a complex Banach algebra](../../operator-algebras/spectral-radius-formula.md): for this finite matrix the spectral radius is the largest modulus of its complex eigenvalues. Its logarithm measures exponential change per repetition, not per unit length or time.

## Proof depends on

- [Normal modes of a string with fixed ends](../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md): use just the separated wave equation on a homogeneous segment, not fixed endpoint conditions. Write $u=e^{-i\omega t}v(x)$ and take real parts if desired. Then $v^{\prime\prime}+(\omega/c_j)^2v=0$. The state $(v,p_jv^\prime/\omega)$ is continuous at the joins. Solving the initial-value problem with sines and cosines yields the layer matrix with first row $(\cos\theta_j,\sin\theta_j/Z_j)$ and second row $(-Z_j\sin\theta_j,\cos\theta_j)$, where $\theta_j=\omega\tau_j$. Both determinants equal one. Multiplying in order, $M=M_2M_1$, gives half-trace $D=\cos\theta_1\cos\theta_2-h\sin\theta_1\sin\theta_2$, with $h=(Z_1/Z_2+Z_2/Z_1)/2\ge1$.
- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md): the discriminant test follows directly for our piecewise coefficients: the multipliers are the roots of $\lambda^2-2D\lambda+1=0$. For $|D|\le1$ both moduli are one; otherwise the larger modulus is $|D|+\sqrt{D^2-1}$. Hence $\gamma=\operatorname{arcosh}(\max(1,|D|))$. Cauchy–Schwarz gives $|D|\le(\cos^2\theta_1+h^2\sin^2\theta_1)^{1/2}\le h$. Since $h=\cosh(\log(Z_1/Z_2))$, this proves the bound. For $h=1$, $D=\cos(\theta_1+\theta_2)$. For $h>1$, equality at $h$ forces $\cos\theta_1=0$ in the second inequality and then $|\sin\theta_2|=1$ in the trace formula. Conversely those two conditions give $|D|=h$. If $\tau_2/\tau_1=p/q$ is reduced, simultaneous odd quarter-waves force a ratio of odd integers. When $p,q$ are odd, take $\omega=q\pi/(2\tau_1)$. Otherwise equality is impossible, and the continuous trace is periodic in $\omega$ with period $2\pi q/\tau_1$, so its maximum attenuation has a strict deficit.

For irrational $r=\tau_2/\tau_1$ take $\omega=(k+1/2)\pi/\tau_1$. The phases $r(k+1/2)$ modulo one come arbitrarily close to $1/2$ at arbitrarily large $k$. Indeed the pigeonhole principle applied to $0,r,\ldots,Nr$ modulo one gives a positive integer step $m$ for which $mr$ differs from an integer by a signed distance $d$ with $0<|d|\le1/N$. Starting at any tail index, the next $\lfloor1/|d|\rfloor+1$ points obtained by incrementing the index by $m$ leave gaps at most $|d|$ around the circle. Let $N$ grow. Along such frequencies $|\sin\theta_1|=1$ and $|\sin\theta_2|\to1$, proving the asserted supremum; exact attainment would make $r$ rational. Finally, equal travel times give $D=1-(1+h)\sin^2(\omega\tau)$. The inequality $|D|>1$ is exactly $|\sin(\omega\tau)|>\sqrt{2/(1+h)}=2\sqrt{Z_1Z_2}/(Z_1+Z_2)$, giving the listed open intervals.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=81), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.5, printed p. 71, for the one-interface wave equations, continuity of displacement and positive scaling of the spatial derivative. Here that scaling enforces traction continuity. The periodic cell, optimal attenuation, arithmetic attainment criterion and equal-travel-time band edges are deductions here.
