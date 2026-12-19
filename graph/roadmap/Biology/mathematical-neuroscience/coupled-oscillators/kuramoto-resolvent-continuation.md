# Continuation of first-mode resolvent pairings

Let $K>0$ and let $g$ be the standard Gaussian density or an even, bounded rational probability density strictly decreasing on $[0,\infty)$. For $\phi,\psi$ in the corresponding upper test space $X_+$, consider the scalar pairing

$$
F_{\phi,\psi}(\lambda)=((\lambda I-T_1)^{-1}\phi,\psi^*)
$$

on the part of the right half-plane in the resolvent set. For $u=1,\phi,\psi,\phi\psi$ put

$$
A_u(\lambda)=\int_{\mathbb R}\frac{u(\omega)g(\omega)}{\lambda-i\omega}\,d\omega+
\begin{cases}
0,&\operatorname{Re}\lambda>0,\\
2\pi(ug)(-i\lambda),&\operatorname{Re}\lambda<0.
\end{cases}
$$

On the axis take the limit from the right. Then $A_1=D_+$ and the pairing has meromorphic continuation across the imaginary axis given by

$$
F_{\phi,\psi}=A_{\phi\psi}+
\frac{(K/2)A_\phi A_\psi}{1-(K/2)D_+}.
$$

This continues scalar matrix elements, not the bounded operator resolvent through its continuous spectrum.

## Depends on

- [Linear operators for Kuramoto phase modes](kuramoto-mode-operators.md)
- [Analytic test spaces](kuramoto-test-spaces.md)
- [Resonance poles and the function $D_+$](kuramoto-resonance-poles.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), Lemmas 4.1–4.2, (4.2), (4.5)–(4.8), specialized to the test spaces of §§4.2–4.3.
