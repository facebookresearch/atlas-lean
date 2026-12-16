# Radii-polynomial validation of a stable manifold parameterization at an equilibrium

A numerically computed Taylor polynomial for the stable manifold chart of an equilibrium is within an explicit distance $r$ of a true chart, uniformly on a polydisc, as soon as finitely many radii polynomials are negative at $r$.

**Setting.** Let $g : \mathbb{R}^n \to \mathbb{R}^n$ be a polynomial vector field with real coefficients, extended to $\mathbb{C}^n$, and let $p \in \mathbb{R}^n$ with $g(p) = 0$. Let $\lambda_1, \dots, \lambda_d$ be all the eigenvalues of $Dg(p)$ with negative real part, non-resonant, with eigenvectors $\xi_i$, ordered and normalized as in [Real charts from conjugation-symmetric Taylor coefficients](real-charts-from-conjugation-symmetric-coefficients.md) ($\lambda^* = \lambda$, $\xi^* = \xi$, with $s$ conjugate pairs), and let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$. Fix $\nu \in (0, \infty)^d$ with $\nu^* = \nu$ and write $\nu^k = \nu_1^{k_1} \cdots \nu_d^{k_d}$.

**Spaces.** Let $W^\nu$ be the space of complex sequences $w = (w_k)_{k \in \mathbb{N}^d}$ with $\|w\|_\nu = \sum_k |w_k|\,\nu^k < \infty$; it is a Banach algebra under the convolution $(w * \tilde w)_k = \sum_{\hat k \le k} w_{k - \hat k}\tilde w_{\hat k}$. Let $X = (W^\nu)^n$ with the norm $\|x\| = \max_j \|x^j\|_\nu$; an element $x = a = (a_k)_k$, $a_k = (a^1_k, \dots, a^n_k) \in \mathbb{C}^n$, defines $P(\theta) = \sum_k a_k\theta^k$ on the closed polydisc $B_\nu = \{\theta \in \mathbb{C}^d : |\theta_i| \le \nu_i\}$. Extend the involution of the symmetry page componentwise to $X$, and let $X^{\mathrm{sym}} = \{x \in X : x^* = x\}$.

**Zero-finding problem.** For $x = a \in X$ let $c_k(a)$ be the coefficients of $g(P(\theta))$, computed with convolution products; since $g$ is a polynomial and $W^\nu$ is a Banach algebra, $c(a) = (c_k(a))_k \in X$. Multiplication by $k \cdot \lambda$ need not map $X$ into $X$, so define $f$ on the weighted domain $\mathcal{D} = \{a \in X : ((k \cdot \lambda)\,a_k)_k \in X\}$, with values in $X$, by $f_0(x) = a_0 - p$, $f_{e_i}(x) = a_{e_i} - \xi_i$ for $i = 1, \dots, d$, and $f_k(x) = (k \cdot \lambda)\,a_k - c_k(a)$ for $|k| \ge 2$.

**Newton-like operator.** Fix $m \in \mathbb{N}^d$ with $m^* = m$ and every $m_i \ge 1$ (so that $0$ and every $e_i$ lie in $I_m$), let $I_m = \{k \in \mathbb{N}^d : k \le m \text{ componentwise}\}$, let $\pi_m x = (x_k)_{k \in I_m}$, and let $\hat x \in X$ have $\hat x_k = 0$ for $k \notin I_m$. Let $A^s_m$ be a square matrix acting on $\pi_m X$ that commutes with the involution induced on $\pi_m X$, and define the linear operator $A$ by $(Ax)_k = (A^s_m\pi_m x)_k$ for $k \in I_m$ and $(Ax)_k = x_k/(k \cdot \lambda)$ for $k \notin I_m$, and the Newton-like operator $T(x) = x - Af(x)$. Since $\pi_m f(x)$ involves only finitely many coordinates of $x$, $|k \cdot \lambda| \ge |k|\min_i|\operatorname{Re}\lambda_i|$, and $x_k - (Af(x))_k = c_k(a)/(k \cdot \lambda)$ for $k \notin I_m$, the formulas $T(x)_k = x_k - (A^s_m\pi_m f(x))_k$ for $k \in I_m$ and $T(x)_k = c_k(a)/(k \cdot \lambda)$ for $k \notin I_m$ define $T$ as a map $X \to X$, smooth because $g$ is polynomial, and it agrees with $x - Af(x)$ on $\mathcal{D}$. Let $Y = (Y^1, \dots, Y^n)$ be nonnegative numbers and $Z^1(r), \dots, Z^n(r)$ polynomials in $r$ with nonnegative coefficients such that, for all $r \ge 0$ and all $v, w \in X$ with $\|v\|, \|w\| \le 1$,

$$\big\|(T\hat x - \hat x)^j\big\|_\nu \le Y^j, \qquad \big\|\big(DT(\hat x + rv)\,rw\big)^j\big\|_\nu \le Z^j(r) \qquad (j = 1, \dots, n),$$

and define the **radii polynomials** $p^j(r) = Y^j + Z^j(r) - r$.

**Statement.** Suppose $r > 0$ satisfies $p^j(r) < 0$ for every $j = 1, \dots, n$. Then $T$ is a contraction on the closed ball $\overline{B}_{\hat x}(r) = \{x \in X : \|x - \hat x\| \le r\}$ and has a unique fixed point $\tilde x = \tilde a$ in it. If moreover this closed ball meets $X^{\mathrm{sym}}$ (for instance $\hat x^* = \hat x$) and $A^s_m$ is invertible, then:

1. $\tilde a \in \mathcal{D}$, $f(\tilde a) = 0$ and $\tilde a^* = \tilde a$, so $P(\theta) = \sum_k \tilde a_k\theta^k$ solves the invariance equation $DP(\theta)\Lambda\theta = g(P(\theta))$ on the interior of $B_\nu$, with $P(0) = p$ and $\partial_{\theta_i}P(0) = \xi_i$;
2. $P$ is real on $B^{\mathrm{sym}}_\nu$, and for every $\theta$ in the interior of $B_\nu$ the point $P(\theta)$ lies in the stable set of $p$;
3. with $P_m(\theta) = \sum_{k \in I_m}\hat a_k\theta^k$ the polynomial of $\hat x = \hat a$, for every $j = 1, \dots, n$,

$$\sup_{\theta \in B_\nu}\big|P^j(\theta) - P^j_m(\theta)\big| \le \|\tilde a^j - \hat a^j\|_\nu \le r, \qquad |\tilde a^j_k| \le \frac{r}{\nu^k} \quad \text{for } k \notin I_m .$$

The conditions $p^j(r) < 0$ are finitely many inequalities, which can be checked rigorously with interval arithmetic. Unstable manifolds follow by replacing $g$ with $-g$.

## Depends on

- [Non-resonant homological equations at an equilibrium](non-resonant-homological-equations-at-an-equilibrium.md): the non-resonance condition and the coefficients $c_k$.
- [Real charts from conjugation-symmetric Taylor coefficients](real-charts-from-conjugation-symmetric-coefficients.md): the involutions and the slice $B^{\mathrm{sym}}_\nu$.
- [Invariance equation semiconjugates the flow near an equilibrium to a linear flow](invariance-equation-semiconjugates-flow-at-equilibrium.md): the invariance equation and the stable set.

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)
- [Real charts from conjugation-symmetric Taylor coefficients](real-charts-from-conjugation-symmetric-coefficients.md): reality on the slice.
- [Invariance equation semiconjugates the flow near an equilibrium to a linear flow](invariance-equation-semiconjugates-flow-at-equilibrium.md), applied on polydiscs $B_{\nu'}$ with $\nu'_i < \nu_i$.

## Expansion

A good breakdown follows the source: (i) the sequence-space reformulation, with the Banach algebra $W^\nu$ (§3.1) and the map $f$ (§3.2, (38)), and the fact that $f$ commutes with the involution, Lemma 4.1; (ii) the parametrized Newton–Kantorovich criterion, Lemma 4.6, that negative radii polynomials make $T$ a contraction on the closed ball (the source cites earlier work for its proof); (iii) symmetry of the fixed point and the passage from fixed point to zero when $A^s_m$ is invertible, Lemmas 4.3–4.5; (iv) the identification of a zero with a chart of the stable manifold, Lemma 4.2 with Lemmas 2.1, 2.6 and 2.7(a); (v) the phase-space and tail estimates (55)–(56) of Remark 4.2; and (vi) the explicit construction of $Y$ and $Z(r)$ for a given vector field, worked out for the Lorenz system in §5.1. The resonant cases, with the extended maps (39) for a double eigenvalue and (40) for a regular resonance, are separate statements of the same form.

## Sources

- J. B. van den Berg, J. D. Mireles James and C. Reinhardt, *Computing (un)stable manifolds with validated error bounds: non-resonant and resonant spectra*, J. Nonlinear Sci. 26(4) (2016), 1055–1095, §2 (setup with $g$ analytic and unstable manifolds via $-g$), §3.1–§3.2, the space (34), the convolution (35), the norm (37) and the map (38), and §4, the operator (41), the projection and index set (46)–(48), the operator $A$ in (49), Lemmas 4.1–4.6, Definition 4.1 with the bounds (52)–(53) and the radii polynomials (54), and Remark 4.2 with the estimates (55)–(56); section, lemma and equation numbers as in the authors' manuscript dated 2 June 2015. The statement above is the non-resonant case for a polynomial vector field.
