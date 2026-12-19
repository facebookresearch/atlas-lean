# Scaled Particle Theory Reversible Cavity Work

For hard spheres the work to create a cavity of radius $r\le\sigma/2$ is exactly $-k_BT\ln(1-\tfrac{4\pi}{3}\rho r^3)$, and a cubic continuation matched to second order at $\sigma/2$ forces the equation of state $\beta p/\rho=(1+\eta+\eta^2)/(1-\eta)^3$.

Consider a homogeneous, translation-invariant hard-sphere fluid in $\mathbb{R}^3$ with diameter $\sigma>0$, density $\rho>0$, $\beta>0$, and packing fraction $\eta=\pi\rho\sigma^3/6\in(0,1)$. For $r\ge0$ let $p_0(r)$ be the probability that the open ball of radius $r$ about a fixed point contains no sphere center, and define the cavity work $W(r)=-\beta^{-1}\ln p_0(r)$. Let $G(r)$ be the ratio of the mean density of centers at the cavity surface to $\rho$, so that exactly $\beta W'(r)=4\pi r^2\rho\,G(r)$ for $r>0$, and $G(\sigma)=g(\sigma^+)$ is the contact value of the radial distribution function. Let $p$ denote the pressure, related to contact by $\beta p/\rho=1+4\eta\,G(\sigma)$.

**Theorem.** (i) For $0\le r\le\sigma/2$,

$$
\beta W(r)=-\ln\Bigl(1-\frac{4\pi}{3}\rho r^3\Bigr).
$$

(ii) Suppose in addition that on $[\sigma/2,\infty)$ the function $W$ is a polynomial of degree at most $3$ whose $r^3$ coefficient is $\tfrac{4\pi}{3}p$, and that $W$, $W'$ and $W''$ are continuous at $r=\sigma/2$. Then

$$
\frac{\beta p}{\rho}=\frac{1+\eta+\eta^2}{(1-\eta)^3}.
$$

## Context

Scaled particle theory links cavity statistics, surface tension and the equation of state, and it underlies modern theories of hydrophobic solvation and fundamental measure density functionals. Its equation of state coincides with the Percus-Yevick compressibility result.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), any two points of an open ball of radius at most $\sigma/2$ are less than $\sigma$ apart, so at most one center lies inside; hence $1-p_0(r)$ is the expected number of centers in the ball, which is $\tfrac{4\pi}{3}\rho r^3$ by translation invariance. For (ii), with $s=\sigma/2$ one has $\beta W(s)=-\ln(1-\eta)$, $\beta W'(s)=3\eta/(s(1-\eta))$ and $\beta W''(s)=(6\eta+3\eta^2)/(s^2(1-\eta)^2)$, which fix the cubic up to $p$. Evaluating $\beta W'(\sigma)=4\pi\sigma^2\rho G(\sigma)$ and substituting the contact relation gives the linear equation $Z(1-\eta)=(1+\eta+\eta^2)/(1-\eta)^2$ for $Z=\beta p/\rho$. Prerequisites include the hard-core packing lemma, translation invariance of the one-body density, and the exact surface-density formula for $W'$.

## Sources

- [H. Reiss, H. L. Frisch and J. L. Lebowitz, Statistical mechanics of rigid spheres, J. Chem. Phys. 31 (1959) 369-380](https://doi.org/10.1063/1.1730361)
