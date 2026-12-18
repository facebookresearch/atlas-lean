# Resonance Instability of Impulse Multiple-Time-Step Methods

For a harmonic fast force integrated exactly and a slow linear force applied as impulses, the impulse multiple-time-step method is exponentially unstable for outer steps just below every integer multiple of half the fast period, however accurately the fast motion is resolved.

Fix $\omega>0$ and $\kappa>0$ and consider $\ddot q=-\omega^2q-\kappa q$ with $q\in\mathbb{R}$, whose exact solutions are bounded. The impulse method with outer step $h>0$ and exact inner propagation is the linear map $\Psi_h=K_{h/2}R_hK_{h/2}$ on $(q,p)\in\mathbb{R}^2$, where

$$
K_t=\begin{pmatrix}1&0\\-\kappa t&1\end{pmatrix},\qquad R_h=\begin{pmatrix}\cos\omega h&\omega^{-1}\sin\omega h\\-\omega\sin\omega h&\cos\omega h\end{pmatrix}.
$$

Then $\det\Psi_h=1$ and

$$
\operatorname{tr}\Psi_h=2\cos\omega h-\frac{\kappa h}{\omega}\sin\omega h .
$$

Theorem. For every integer $k\ge1$ there is $\varepsilon_k>0$ such that for all $h$ with $k\pi/\omega-\varepsilon_k<h<k\pi/\omega$ one has $|\operatorname{tr}\Psi_h|>2$; hence $\Psi_h$ has a real eigenvalue of modulus greater than one and $\|\Psi_h^N\|\to\infty$ exponentially as $N\to\infty$. More precisely, for every $h>0$ write $\omega h=k\pi+\delta$ with $k=\lceil\omega h/\pi\rceil$ and $-\pi<\delta\le0$; then $|\operatorname{tr}\Psi_h|>2$ holds if and only if $-2\arctan\bigl(\kappa h/(2\omega)\bigr)<\delta<0$.

## Context

This is the linear-stability mechanism behind the step-size barrier of multiple-time-stepping in biomolecular simulation: outer steps cannot approach half the period of the fastest motions (about 5 fs for bond vibrations), whatever inner step is used.

## Depends on

- [Reversibility and Symplecticity of the RESPA Multiple-Time-Step Integrator](respa-trotter-reversible-symplectic.md)

## Proof depends on

None.

## Expansion

The trace is invariant under the cyclic similarity $K_{h/2}R_hK_{h/2}\sim R_hK_h$, and a direct product gives the stated formula; the determinant is one since each factor has determinant one. Writing $\omega h=k\pi+\delta$, the trace equals $(-1)^k\sqrt{4+c^2}\cos(\delta+\alpha)$ with $c=\kappa h/\omega$ and $\alpha=\arctan(c/2)\in(0,\pi/2)$, so its modulus exceeds two exactly when $\cos(\delta+\alpha)>\cos\alpha$ or $\cos(\delta+\alpha)<-\cos\alpha$; for $-\pi<\delta\le0$ one has $-\pi+\alpha<\delta+\alpha\le\alpha<\pi-\alpha$, so the second case is impossible and the first is exactly $-2\alpha<\delta<0$. This interval is nonempty for each $k$, and since $\alpha$ depends continuously on $h$ and is positive at $h=k\pi/\omega$ one obtains $\varepsilon_k>0$. For a real $2\times2$ matrix of determinant one with $|\operatorname{tr}|>2$ the eigenvalues are $\lambda,\lambda^{-1}$ real with $|\lambda|>1$, giving exponential growth; the needed sub-lemmas are this eigenvalue dichotomy and the harmonic addition formula.

## Sources

- J. J. Biesiadecki, R. D. Skeel, Dangers of multiple time step methods, J. Comput. Phys. 109 (1993) 318-328. [doi:10.1006/jcph.1993.1220](https://doi.org/10.1006/jcph.1993.1220)
