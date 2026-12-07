# Worst-case to average-case reduction for CLWE

This page asks how two forms of decision continuous learning with errors (CLWE) relate. In the worst-case form the hidden direction is arbitrary. In the average-case form it is uniformly random on the unit sphere.

Let $\rho_s(x)=\exp(-\pi\|x/s\|^2)$, $\rho=\rho_1$, and let $D_{\mathbb{R}^n}$ be the distribution on $\mathbb{R}^n$ with density $\rho(y)$ (the Gaussian of covariance $\frac1{2\pi}I_n$), $D_{\mathbb{R},\beta}$ the one-dimensional distribution with density $\rho_\beta(x)/\beta$. Let $U([0,1))$ be the uniform distribution on $[0,1)$. Fix $\beta,\gamma>0$.

For a unit vector $w\in\mathbb{R}^n$, the **CLWE distribution** $A_{w,\beta,\gamma}$ on $\mathbb{R}^n\times[0,1)$ is the law of $(y,z)$ with $y\sim D_{\mathbb{R}^n}$, $e\sim D_{\mathbb{R},\beta}$ independent of $y$, and $z=(\gamma\langle y,w\rangle+e)\bmod1$. Here $\langle\cdot,\cdot\rangle$ is the standard inner product, and $x\bmod1$ is the fractional part of $x$.

The average-case problem $\mathrm{CLWE}_{\beta,\gamma}$ asks to distinguish independent samples of $A_{w,\beta,\gamma}$, for one uniformly random unit vector $w$ fixed for all samples, from independent samples of $D_{\mathbb{R}^n}\times U([0,1))$. The worst-case decision problem asks to make the same distinction for every fixed unit vector $w$. A uniformly random rotation is an orthogonal matrix $R$ drawn from the uniform (Haar) distribution on rotations of $\mathbb{R}^n$.

**Lemma.** The worst-case decision problem (distinguish for every fixed $w$) reduces in polynomial time to the average-case one by applying one uniformly random rotation to all samples, since $D_{\mathbb{R}^n}$ is rotation invariant.

## Proof sketch

The random-rotation reduction maps $(y,z)$ to $(Ry,z)$, with one uniformly random rotation $R$ fixed for all samples; then $Ry\sim D_{\mathbb{R}^n}$ and $\langle Ry,Rw\rangle=\langle y,w\rangle$, while $Rw$ is uniform on the sphere and the null distribution is unchanged.

## Depends on

- [Decision continuous learning with errors](decision-continuous-learning-with-errors.md)

## Proof depends on

None.

## Sources

- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC 2021; numbers from arXiv:2005.09595v2, Section 2.3: Claim 2.22.
- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS 2022; numbers from arXiv:2204.02550v3, the lemma labelled `wc-to-ac-clwe`, credited there to Claim 2.22 of Bruna, Regev, Song and Tang.
