# The Gaussian Kuramoto center mode at critical coupling

Let $g$ be the standard Gaussian density and $K=K_c=2/(\pi g(0))$. The only resonance pole on the imaginary axis is $0$. Its generalized eigenfunction $\mu_0\in\operatorname{Exp}_-'$ is given, for $\phi\in\operatorname{Exp}_+$, by

$$
\langle\mu_0\mid\phi^*\rangle=\lim_{x\downarrow0}
\int_{\mathbb R}\frac{\phi(\omega)g(\omega)}{x-i\omega}\,d\omega.
$$

In particular $\langle\mu_0\mid P_0\rangle=2/K_c$ and $T_1^\times\mu_0=0$, where $\langle T_1^\times\xi\mid u\rangle=\langle\xi\mid T_1^*u\rangle$ uses the Hilbert adjoint on lower tests. The generalized center space, the span of the generalized eigenfunctions at imaginary-axis poles, is the complex line $\mathbb C\mu_0$.

Set $D_0=(1-(K_c/2)D_+)'(0)$, differentiating the continued function. Then $D_0>0$ and the center projection on embedded upper tests $q\in\operatorname{Exp}_+$ is

$$
\Pi_c\iota(q)=\frac{K_c}{2D_0}\langle\mu_0\mid q^*\rangle\mu_0.
$$

## Depends on

- [Linear operators for Kuramoto phase modes](kuramoto-mode-operators.md)
- [Analytic test spaces](kuramoto-test-spaces.md)
- [Resonance poles](kuramoto-resonance-poles.md)

## Proof depends on

- [Range of the test pairing](kuramoto-test-pairing.md)
- [Resonance expansion of the linearized flow](kuramoto-resonance-expansion.md)

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), (5.14)–(5.16), Theorem 5.6, (5.45)–(5.46), Theorem 5.12, proof of Proposition 5.13(iii), (7.78)–(7.79), (7.87) and Lemma 7.12.
