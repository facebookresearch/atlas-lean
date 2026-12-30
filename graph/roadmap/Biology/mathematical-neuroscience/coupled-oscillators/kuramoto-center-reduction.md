# Center-manifold reduction for the Gaussian Kuramoto equation

Use the standard Gaussian density $g$, $K_c=2/(\pi g(0))$ and $K=K_c+\varepsilon>0$. Consider the positive-mode hierarchy in $\operatorname{Exp}_-'$: replace each linear operator $T_j$ by the transpose of its Hilbert adjoint, use $\eta=\langle Z_1\mid P_0\rangle$, and embed ordinary functions by $\iota$. Thus $\dot Z_1=T_1^\times Z_1-(K/2)\overline\eta Z_2$; for $j\ge2$ the two nonlinear terms are unchanged.

For $|\varepsilon|$ sufficiently small there is a local invariant center manifold near zero with one complex coordinate $\alpha$. It is a real $C^1$ graph depending $C^1$ on $\varepsilon$ over the critical direction in the first mode:

$$
Z_1=\frac{K_c}{2}\alpha\mu_0+Y_1,\qquad \Pi_c Y_1=0.
$$

Here $\Pi_c$ uses the continuous extension on the closure of $\iota(V_p)$, where $p>0$ is fixed and $V_p$ consists of upper tests bounded on $0\le\operatorname{Im}z\le 2p$. This does not assume continuity on the entire dual. The deviations $Y_1,Z_2,Z_3,\ldots$ are each $O((|\alpha|+|\varepsilon|)^2)$ against each fixed lower test. Local invariance means the evolution on the graph stays on it while in the defining neighborhood. For the closure use convergence in every dual test norm

$$
\|\xi\|^*_{\beta,n}=\sup_{\|\phi\|_{\beta,n}=1}|\langle\xi\mid\phi^*\rangle|
$$

for every integer $\beta\ge0$, $n\ge1$. For sequences of modes on the graph require this convergence uniformly over the mode index.

With the critical normalization $D_0>0$, the reduced dynamics and observable satisfy, as $(\alpha,\varepsilon)\to(0,0)$,

$$
\begin{aligned}
\dot\alpha&=\frac{\alpha}{D_0 K_c}
\left(\varepsilon+\frac{\pi g''(0)K_c^4}{16}|\alpha|^2\right)\\
&\quad+O\big(|\varepsilon||\alpha|^2+\varepsilon^2|\alpha|+|\varepsilon|^3+|\alpha|^4\big),\\
\eta&=\alpha+O\big((|\alpha|+|\varepsilon|)^2\big).
\end{aligned}
$$

## Depends on

- [Kuramoto moment hierarchy](kuramoto-moment-hierarchy.md)
- [Linear operators for the modes](kuramoto-mode-operators.md)
- [Analytic test spaces](kuramoto-test-spaces.md)
- [Critical mode, projection and normalization](kuramoto-critical-mode.md)

## Proof depends on

- [Resonance expansion of the linearized flow](kuramoto-resonance-expansion.md)

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), (5.35)–(5.38), Proposition 5.13, (6.2)–(6.4), Theorem 7.1(I), (7.4)–(7.6), the definition of $V_p$ on p. 52, (7.31)–(7.33) and the convergence criterion on p. 57, §7.5, (7.82)–(7.89), (7.95)–(7.98) and Lemma 7.12.
