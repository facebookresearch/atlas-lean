# Resolvent-positive operators and their spectral bound

Let $X\ne0$ be a real Banach space with a closed convex cone $X_+$ satisfying $X_+\cap(-X_+)=\{0\}$, and write $x\le y$ when $y-x\in X_+$. Assume that the cone is

- **generating**: $X=X_+-X_+$;
- **normal**: there is a constant $N$ with $\|x\|\le N\|y\|$ whenever $0\le x\le y$.

A linear map $S:D\to X$ on a linear subspace $D\subseteq X$ is **positive** if $Sx\ge0$ for every $x\in D$ with $x\ge0$. For linear maps with the same domain, $S\le T$ means that $T-S$ is positive.

Let $A:D(A)\to X$ be linear, with $D(A)$ a linear subspace of $X$. Its resolvent set $\rho(A)$ is the set of $\lambda\in\mathbb C$ for which $\lambda-A$, extended to the complexifications of $D(A)$ and $X$, is a bijection onto the complexification of $X$ with bounded inverse; its spectrum is $\sigma(A)=\mathbb C\setminus\rho(A)$. For real $\lambda\in\rho(A)$ the inverse $(\lambda-A)^{-1}$ maps $X$ into $X$. The complexification $X\oplus iX$ carries a norm such as $\|x+iy\|=\sup_\theta\|x\cos\theta-y\sin\theta\|$; every norm equivalent to $\|x\|+\|y\|$ gives the same bounded operators, the same spectra and the same spectral radii.

The operator $A$ is **resolvent-positive** if there is a real $\omega$ such that $(\omega,\infty)\subseteq\rho(A)$ and $(\lambda-A)^{-1}$ is positive for every $\lambda>\omega$. No density of $D(A)$ is required.

The **spectral bound** of $A$ is $s(A)=\sup\{\operatorname{Re}\lambda:\lambda\in\sigma(A)\}\in[-\infty,+\infty]$, with $\sup\emptyset=-\infty$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Expansion

Find the locators of the definitions in the papers of Arendt and Thieme, compare the definitions with them, and record any difference in the assumptions on the cone.

## Sources

- W. Arendt, Resolvent positive operators, Proceedings of the London Mathematical Society (3) 54 (1987), 321–349 (not read; unverified).
- H. R. Thieme, Spectral bound and reproduction number for infinite-dimensional population structure and time heterogeneity, SIAM Journal on Applied Mathematics 70 (2009), 188–211, <https://doi.org/10.1137/080732870> (not read; unverified).
