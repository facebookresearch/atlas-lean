# Dissipation of heat pulses under a hyperbolic toral map

On $\mathbb T^2=\mathbb R^2/(2\pi\mathbb Z)^2$ with Haar probability, consider a heat pulse of duration $\epsilon>0$ with a fixed real symmetric positive semidefinite diffusion matrix $Q$, followed by the pullback $Uf(x)=f(A^\top x)$, where $A\in SL(2,\mathbb Z)$ has trace greater than two. Write $P_\epsilon=U\exp(\epsilon\operatorname{tr}(Q\nabla^2))$ for one step. Use the mean-zero space $L^2_0$, since constants do not dissipate. The eigenvalues of the **frequency** map $A$ are $\lambda>1$ and $\lambda^{-1}$. Choose real unit eigenvectors $u,w$ in that order (not necessarily orthogonal), and write each vector $v=xu+yw$. Set

$$a=u^\top Qu,\qquad b=w^\top Qw,\qquad c=u^\top Qw,\qquad S_n=\frac{\lambda^n-\lambda^{-n}}{\lambda-\lambda^{-1}}.$$

For odd and even step counts use respectively the two quadratic forms

$$H_o(v)=a x^2+b y^2,\qquad H_e(v)=\lambda^{-1}a x^2+\lambda b y^2,\qquad C(v)=2cxy.$$

In either parity $p\in\{o,e\}$ the exact norm is $\|P_\epsilon^n\|_{L^2_0\to L^2_0}=e^{-\epsilon D_n}$, where

$$D_n=\inf_{0\ne v\in\mathbb Z^2}\big[S_nH_p(v)+nC(v)\big].$$

If $a,b>0$ (possible even for a rank-one $Q$), define $m_p=\min_{v\ne0} H_p(v)$ on the integer lattice and $c_p=\min\{C(v):H_p(v)=m_p\}$ there. For all sufficiently large $n$ of this parity the **exact**, not only asymptotic, formula is

$$D_n=S_n m_p+n c_p.$$

The minimizing centered frequencies are exactly those at which both minima are achieved. The corresponding input frequencies are $A^{-\lfloor n/2\rfloor}v$; an input attains the norm exactly when its Fourier support is in that set (for these large $n$). For a fixed norm threshold $0<\delta<1$, the first $n\ge1$ with $\|P_\epsilon^n\|\le\delta$ is $\log(1/\epsilon)/\log\lambda+O_{A,Q,\delta}(1)$ as $\epsilon\downarrow0$.

If $a=0$ or $b=0$, the operator norm is **one at every finite step count**. For $Q\ne0$ in this case and $n\ge1$, no nonzero input attains that norm; for $Q=0$ the dynamics is unitary. For the standard cat map $A=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ and isotropic $Q=I$, one instead has $D_n=S_n$ for every $n\ge1$, with $\lambda=(3+\sqrt5)/2$. The centered minimizing vectors are $\pm(1,0),\pm(0,1)$ for odd $n$ and $\pm(1,0),\pm(1,1)$ for even $n$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md): use the product of two circles with the angle period $2\pi$ and normalized area $dx/(2\pi)^2$. The nonconstant integer characters are the Fourier coordinates of the mean-zero subspace.
- [Torus](../../../../../Dynamics/ergodic-theory/lax-approximation-theorem/torus.md): the page uses $\mathbb T^2$ with angle period $2\pi$ in each coordinate, that is $\mathbb R^2/(2\pi\mathbb Z)^2$ instead of $(\mathbb R/\mathbb Z)^2$.
- [Haar measure](../../../../../MeasureTheory/haar-measure/is-haar-measure.md): the Haar probability on $\mathbb T^2$ is the normalized area $dx/(2\pi)^2$.
- [Hyperbolic linear map](../../../../../Dynamics/smooth-dynamics/stable-manifold-theorem/is-hyperbolic-linear.md): $A$ has trace greater than two, so it has no eigenvalue of modulus one.

## Proof depends on

- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the characters $e^{ik\cdot x}$, $k\in\mathbb Z^2$, form an orthonormal basis of $L^2(\mathbb T^2)$, on which the heat pulse acts diagonally.
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): the squared norm of an input is the sum of its squared Fourier coefficients, so the operator norm is the supremum of the per-frequency factors.
- [Haar correlations and inverse-fibre averages](../../../../../Dynamics/ergodic-theory/mixing/toral-endomorphisms/haar-correlations-and-inverse-fibres.md): composing with a fixed integer matrix sends each character to the character at the transformed frequency.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bounds the cross term by $|c|\le\sqrt{ab}$, hence $|C(v)|\le H_p(v)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.20)–(4.5.22), printed p. 162, for angular Parseval and the orthogonal character modes; §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the separated time decay of a scalar heat mode. The toral orbit formula, sharp two-term minima and ties, singular cases, dissipation time and exact cat-map example are deductions here.
