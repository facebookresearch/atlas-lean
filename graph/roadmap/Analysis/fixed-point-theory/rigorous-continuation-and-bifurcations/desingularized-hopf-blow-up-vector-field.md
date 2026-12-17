# Desingularized blow-up vector field for Hopf bifurcations

Near a Hopf bifurcation the periodic orbits shrink to an equilibrium, so a branch of periodic orbits cannot be continued into the bifurcation point as an isolated family of zeros. Writing $u = y + a\bar{u}$ with an equilibrium $y$ and an amplitude $a$ and dividing the vector field by $a$ gives a polynomial vector field for $\bar{u}$ that stays regular at $a = 0$; there it reduces to the linearization at the equilibrium, so a branch of the blown-up problem can be followed, and validated, through the Hopf point.

**Definition (van den Berg–Lessard–Queirolo, (1.2), (5.2)–(5.4)).** Let $f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^n$ be polynomial in $(u, \mu)$. With the normalized period $\tau = L/(2\pi) > 0$ of an $L$-periodic orbit as an extra unknown, set $\lambda := (\tau, \mu)$ and $\tilde{f}(u, \lambda) := \tau f(u, \mu)$; for $\tau > 0$, $u$ is an $L$-periodic solution of $\dot{u} = f(u, \mu)$ with $L = 2\pi\tau$ exactly when $t \mapsto u(\tau t)$ is a $2\pi$-periodic solution of $\dot{u} = \tilde{f}(u, \lambda)$. The formula for $\tilde{f}$ is used as a polynomial for every real $\tau$, but only $\tau > 0$ corresponds to a genuine period. For $\bar{\lambda} := (\tau, a, y, \mu) \in \mathbb{R} \times \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}$ and $\bar{u} \in \mathbb{R}^n$, the **desingularized vector field** is

$$
\bar{f}(\bar{u}, \bar{\lambda}) := \begin{cases} \dfrac{\tilde{f}(y + a\bar{u}, \lambda) - \tilde{f}(y, \lambda)}{a}, & a \ne 0, \\[2mm] D_u \tilde{f}(y, \lambda)\, \bar{u}, & a = 0, \end{cases}
$$

and the **desingularized Hopf problem** asks for $\bar{\lambda}$ and a $2\pi$-periodic $\bar{u} : \mathbb{R} \to \mathbb{R}^n$ with

$$
\dot{\bar{u}} = \bar{f}(\bar{u}, \bar{\lambda}), \qquad f(y, \mu) = 0 ,
$$

supplemented by three scalar equations, each affine in finitely many Fourier coefficients of $\bar{u}$ and in the finite-dimensional unknowns $\bar{\lambda}$: a phase condition, which removes time translations; an amplitude condition, which removes the rescaling $a \mapsto \theta^{-1}a$, $\bar{u} \mapsto \theta\bar{u}$ ($\theta \ne 0$); and a continuation equation. Writing $\bar{u}(t) = \sum_{k \in \mathbb{Z}} v_k e^{ikt}$ with $v_k \in \mathbb{C}^n$, the amplitude condition is $G^C(v) := \langle q^C, v \rangle - 1 = 0$, where $\langle \cdot, \cdot \rangle$ is the source's bilinear form (2.6) on the Fourier modes $|k| \le K$ for a truncation order $K$, and the $k$-th Fourier component of $q^C$ is $k^2 \hat{v}_k$, with $\hat{v}$ the finite Fourier sequence of the interpolated numerical approximation at $s = 1/2$; in particular the mean mode $k = 0$ has weight zero. This affine equation is a linear approximation of the normalization $\frac{1}{2\pi}\int_0^{2\pi} \sum_{i=1}^n |\dot{\bar{u}}_i(t)|^2 \, dt = 1$.

**Properties.**

1. $\bar{f}$ is polynomial in $\bar{u}$, $a$, $y$, $\tau$ and $\mu$; in particular it is smooth across $a = 0$.
2. If $a \ne 0$ and $f(y, \mu) = 0$, then $\bar{u}$ is a $2\pi$-periodic solution of $\dot{\bar{u}} = \bar{f}(\bar{u}, \bar{\lambda})$ exactly when $u := y + a\bar{u}$ is a $2\pi$-periodic solution of $\dot{u} = \tilde{f}(u, \lambda)$.
3. If $a = 0$, the equation $\dot{\bar{u}} = \bar{f}(\bar{u}, \bar{\lambda})$ is the linear constant-coefficient system $\dot{\bar{u}} = \tau D_u f(y, \mu)\bar{u}$; it has a nonconstant $2\pi$-periodic solution only if $\tau \ne 0$ and $\tau D_u f(y, \mu)$ has an eigenvalue $ik$ for some integer $k \ne 0$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Fourier coefficient on the additive circle](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md)

## Proof depends on

None.

## Sources

- J. B. van den Berg, J.-P. Lessard, and E. Queirolo, *Rigorous verification of Hopf bifurcations via desingularization and continuation*, SIAM J. Appl. Dyn. Syst. 20(2) (2021), 573–607, Section 1, (1.1)–(1.6), Section 2, (2.1)–(2.10) and Remarks 2.1, 2.3 and 2.4, and Section 5, (5.2)–(5.6), [DOI:10.1137/20M1343464](https://doi.org/10.1137/20M1343464). Numbering follows the authors' version of the article.
