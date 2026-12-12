# Brydges–Federbush 3D Debye–Hückel exponential screening theorem

In a classical three-dimensional two-component neutral Coulomb system with short-distance regularization, at small plasma parameter the infinite-volume correlation functions exist and all truncated correlations, in particular charge–charge correlations, decay exponentially on the Debye length scale.

Consider two species $\alpha\in\{+,-\}$ of classical point particles in $\mathbb{R}^3$ with charges $e_\pm=\pm e$, $e>0$, equal activities $z_+=z_-=z>0$ (charge symmetry, hence neutrality), and inverse temperature $\beta>0$. Let $v=(-\Delta)^{-1}*\chi$ be a short-distance regularization of the Coulomb kernel $\frac{1}{4\pi|x|}$, where $\chi=\eta*\eta$ for a smooth radial $\eta\ge0$ supported in the ball of radius $a/2$ with $\int\eta=1$, $a>0$. Then $\chi\ge0$ is smooth, radial, of integral one and supported in the ball of radius $a$, and $\hat\chi=\hat\eta^{\,2}\ge0$ because $\hat\eta$ is real; hence $v$ is bounded and positive definite ($\hat v(k)=\hat\chi(k)/|k|^2\ge0$), and by Newton's theorem $v(x)=\frac1{4\pi|x|}$ for $|x|\ge a$. A merely nonnegative bump need not have $\hat\chi\ge0$, which is why the convolution square is used. The energy of particles at $x_1,\dots,x_n$ with species $\alpha_1,\dots,\alpha_n$ is $U=\sum_{i<j}e_{\alpha_i}e_{\alpha_j}v(x_i-x_j)$, which is stable because $v$ is positive definite: $U\ge-\frac n2e^2v(0)$. Let $\rho=\rho_++\rho_-$ be the particle density, define the Debye length by

$$\ell_D^{-2}=\beta\sum_{\alpha}e_\alpha^2\rho_\alpha=\beta e^2\rho,$$

and the plasma parameter $\epsilon=\beta e^2/\ell_D$.

*Theorem.* Hold the regularization length $a$ fixed in units of $\ell_D$. There is $\epsilon_0>0$ such that for every $\epsilon\in(0,\epsilon_0)$:

1. the grand-canonical correlation functions $\rho_{\alpha_1\cdots\alpha_n}(x_1,\dots,x_n)$ of cubes $\Lambda\uparrow\mathbb{R}^3$ converge to translation-invariant infinite-volume limits;
2. the infinite-volume state clusters exponentially: there are $m>0$ with $m\,\ell_D$ bounded below by a constant independent of $\epsilon$, and constants $C_{F,G}$, such that for bounded local observables $F,G$ and translations $\tau_x$,

$$\bigl|\langle F\,\tau_xG\rangle-\langle F\rangle\langle G\rangle\bigr|\le C_{F,G}\,e^{-m|x|};$$

3. in particular the truncated charge–charge correlation $S(x-y)=\sum_{\alpha,\alpha'}e_\alpha e_{\alpha'}\rho^{T}_{\alpha\alpha'}(x,y)$ decays like $e^{-m|x-y|}$, in contrast with the $|x-y|^{-1}$ decay of the bare interaction.

## Context

Research-level mathematical physics. Debye–Hückel theory predicts that a charge in an electrolyte is screened by the potential $e^{-r/\ell_D}/(4\pi r)$; the theorem is the first rigorous proof of exponential screening for a genuine many-body Coulomb system, by a sine-Gordon transformation and a multiscale cluster expansion. Identifying the exact decay rate with $\ell_D^{-1}$ in the limit $\epsilon\to0$ is a refinement of this result.

## Depends on

- [Debye–Hückel screened potential around an ion](debye-hueckel-screened-potential.md)

## Proof depends on

None.

## Expansion

Write the Boltzmann factor via the sine-Gordon transformation as a Gaussian integral over a random field $\phi$ with covariance $v$, so the grand partition function becomes $\int\exp\bigl(2z\int_\Lambda\cos(\beta^{1/2}e\phi)\bigr)\,d\mu_v(\phi)$. Expanding the cosine to second order produces the massive Gaussian field with mass $\ell_D^{-1}$; the remainder is controlled by a cluster expansion in cubes of side comparable to $\ell_D$, with small parameter $\epsilon$, and a Mayer expansion that resums the cube interactions. Exponential decay of the resulting polymer activities gives cluster properties of all correlations. Missing prerequisites: Gaussian measures on distributions with positive definite covariance, the sine-Gordon representation of the Coulomb gas, and convergent polymer (cluster) expansions.

## Sources

- D. C. Brydges and P. Federbush, *Debye screening*, Communications in Mathematical Physics 73 (1980), no. 3, 197–246, doi:10.1007/bf01197700.
