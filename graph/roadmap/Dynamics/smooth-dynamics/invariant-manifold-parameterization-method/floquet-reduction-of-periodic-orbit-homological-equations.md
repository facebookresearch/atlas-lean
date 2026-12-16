# Floquet reduction of the homological equations of a periodic orbit

In the Floquet normal form of a periodic orbit, the periodic linear equations for the Fourier–Taylor coefficients of its stable manifold chart become constant-coefficient equations, which are diagonal in Fourier space, so each Fourier coefficient is found by one division.

**Setting.** Let $f : \mathbb{R}^d \to \mathbb{R}^d$ be real analytic, let $\gamma$ be a periodic solution of $\dot x = f(x)$ with period $\tau > 0$, and let $\Phi$ solve $\dot\Phi = Df(\gamma(t))\Phi$, $\Phi(0) = I$. Let $\Phi(t) = Q(t)e^{Rt}$ be a real Floquet normal form: $Q : \mathbb{R} \to \mathbb{R}^{d \times d}$ is $C^1$, invertible and $2\tau$-periodic, and $R \in \mathbb{R}^{d \times d}$. Differentiating gives

$$Q'(\theta) + Q(\theta)R = Df(\gamma(\theta))\,Q(\theta) \qquad \text{for all } \theta \in \mathbb{R},$$

and $Q(0) = Q(2\tau) = I$, so $\Phi(2\tau) = e^{2\tau R}$.

**1. First-order coefficients.** If $(\lambda, w)$ is a real eigenvalue and eigenvector of $R$, then $a(\theta) = Q(\theta)w$ is a $2\tau$-periodic solution of

$$a'(\theta) + \lambda a(\theta) = Df(\gamma(\theta))\,a(\theta).$$

Conversely, let $\lambda \in \mathbb{R}$ and let $a$ be a $2\tau$-periodic $C^1$ solution of this equation. Then $a(0)$ is an eigenvector of $\Phi(2\tau)$ for the eigenvalue $e^{2\lambda\tau}$, or zero. If moreover $R$ is diagonalizable and $\lambda$ is the only eigenvalue $\mu$ of $R$ with $e^{2\tau\mu} = e^{2\tau\lambda}$, then $Ra(0) = \lambda a(0)$ and $a(\theta) = Q(\theta)a(0)$ for all $\theta$.

**2. Reduction to constant coefficients.** Let $\mu \in \mathbb{C}$ and let $S : \mathbb{R} \to \mathbb{C}^d$ be continuous and $2\tau$-periodic. A $C^1$ function $a : \mathbb{R} \to \mathbb{C}^d$ solves $a' + \mu a = Df(\gamma(\theta))\,a + S$ if and only if $w = Q^{-1}a$ solves

$$w'(\theta) + (\mu I - R)\,w(\theta) = Q(\theta)^{-1}S(\theta).$$

**3. Diagonal form in Fourier space.** Suppose $R = M\Sigma M^{-1}$ with $M$ invertible and $\Sigma = \operatorname{diag}(\varrho_1, \dots, \varrho_d)$. For a $2\tau$-periodic function $u$ write $u_k = \frac{1}{2\tau}\int_0^{2\tau}u(\theta)e^{-\pi i k\theta/\tau}\,d\theta$, $k \in \mathbb{Z}$, so that $u(\theta) \sim \sum_k u_k e^{\pi i k\theta/\tau}$. If $w$ is a $2\tau$-periodic $C^1$ solution of the equation in part 2 and $G = Q^{-1}S$, then $v_k = M^{-1}w_k$ satisfies

$$\Big(\frac{\pi i k}{\tau} + \mu - \varrho_j\Big)\,v_k^{(j)} = \big(M^{-1}G_k\big)^{(j)} \qquad \text{for all } k \in \mathbb{Z}, \ j = 1, \dots, d.$$

Hence, if $\pi i k/\tau + \mu \ne \varrho_j$ for all $k$ and $j$, the equation has at most one $2\tau$-periodic $C^1$ solution, its Fourier coefficients are $v_k^{(j)} = (M^{-1}G_k)^{(j)} / (\pi i k/\tau + \mu - \varrho_j)$, and the solution of the original equation is $a = QMv$.

**4. The homological equations.** Suppose moreover that $\Sigma = \operatorname{diag}(\Lambda_s, \Lambda_u, 0)$, where $\Lambda_s = \operatorname{diag}(\lambda_1, \dots, \lambda_{d_m})$ has real negative entries and every entry of $\Lambda_u$ has positive real part, and that $\lambda_1, \dots, \lambda_{d_m}$ are non-resonant: $\alpha_1\lambda_1 + \dots + \alpha_{d_m}\lambda_{d_m} \ne \lambda_i$ for every $i$ and every $\alpha \in \mathbb{N}^{d_m}$ with $|\alpha| \ge 2$. For such $\alpha$ take $\mu = \alpha \cdot \lambda$. Then $\pi i k/\tau + \mu \ne \varrho_j$ for all $k$ and $j$, so for every continuous $2\tau$-periodic right-hand side $S = R_\alpha$ the homological equation

$$a_\alpha'(\theta) + (\alpha \cdot \lambda)\,a_\alpha(\theta) = Df(\gamma(\theta))\,a_\alpha(\theta) + R_\alpha(\theta)$$

for the coefficient of $\sigma^\alpha$ in the chart of [Fourier–Taylor invariance equation for the stable manifold of a periodic orbit](fourier-taylor-invariance-equation-for-periodic-orbits.md) has at most one $2\tau$-periodic $C^1$ solution, given by the formulas of part 3.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): $\Phi(2\tau)$ in part 1 is the monodromy matrix of $\dot y = Df(\gamma(t))y$ regarded as a $2\tau$-periodic system.
- [Real Floquet factorization with twice the period](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/real-floquet-factorization-with-twice-the-period.md): the real normal form $\Phi(t) = Q(t)e^{Rt}$ with $Q$ of period $2\tau$.

## Proof depends on

- [Coefficient identity for a $C^1$ periodic function](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md): applied componentwise with period $2\tau$, $(w')_k = (\pi i k/\tau)\,w_k$ for $k \ne 0$; for $k = 0$ both sides vanish by periodicity.
- [Injectivity of the Fourier-coefficient map](../../../Analysis/harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/fourier-coeff-injective.md): applied componentwise on $\mathbb{R}/2\tau\mathbb{Z}$, two continuous $2\tau$-periodic solutions with the same Fourier coefficients coincide.

## Remarks

The source's claims beyond the statement above. Theorem 2.12 of the source, whose proof it attributes to the overview paper of Cabré, Fontich and de la Llave, gives existence of a $2\tau$-periodic solution of $a' + \nu a - Df(\gamma)a = R_\alpha$ for every $2\tau$-periodic $R_\alpha$ when $e^{2\nu\tau}$ is not an eigenvalue of $\Phi(2\tau)$; Remark 2.14 uses the formulas of part 3 to compute the chart to any finite order from the Fourier coefficients of $\gamma$ and $Q$.

## Sources

- R. Castelli, J.-P. Lessard and J. D. Mireles James, *Parameterization of invariant manifolds for periodic orbits (I): Efficient numerics via the Floquet normal form*, SIAM J. Appl. Dyn. Syst. 14(1) (2015), 132–167, §2.1, the real Floquet normal form (2); §2.2, Definition 2.9 (resonant eigenvalues); §2.3, the series (16), the first-order equation (17), the homological equations (18), Proposition 2.11 with its proof (part 1) and Theorem 2.12; §2.4, the equation (19) for $Q$, the diagonalization $R = M\Sigma M^{-1}$, the constant-coefficient equation (20), the Fourier solution (21), the reconstruction (22), Remark 2.13 and Remark 2.14; numbering as in the authors' manuscript dated 27 May 2014. The proof of Proposition 2.11 identifies eigenvectors of $R$ with those of $\Phi(2\tau) = e^{2\tau R}$; the hypotheses of the converse in part 1 are those under which this identification holds.
