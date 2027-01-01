# Schmeidler integral representation without additivity

A normalized monotone functional that is additive on comonotonic pairs of bounded functions is the Choquet integral with respect to a unique capacity, and it is superadditive exactly when that capacity is convex.

**Setting.** Let $\Omega$ be a set with algebra $\Sigma$ and $B(\Sigma)$ the uniform closure of the simple $\Sigma$-measurable functions. A capacity is $\nu:\Sigma\to[0,1]$ with $\nu(\emptyset)=0$, $\nu(\Omega)=1$ and $A\subseteq B\Rightarrow\nu(A)\le\nu(B)$. For a simple $\Sigma$-measurable $\varphi$ the Choquet integral is given by the formula below. On its uniform closure $B(\Sigma)$ use the unique sup-norm continuous extension of this formula; the superlevel sets of an arbitrary uniform limit need not belong to the algebra.

$$
\int\varphi\,d\nu=\int_{0}^{\infty}\nu(\{\varphi\ge t\})\,dt+\int_{-\infty}^{0}\bigl[\nu(\{\varphi\ge t\})-1\bigr]\,dt.
$$

Functions $\varphi,\psi$ are comonotonic if $(\varphi(\omega)-\varphi(\omega'))(\psi(\omega)-\psi(\omega'))\ge0$ for all $\omega,\omega'$. The capacity is convex if $\nu(A\cup B)+\nu(A\cap B)\ge\nu(A)+\nu(B)$.

**Theorem (Schmeidler 1986).** Let $I:B(\Sigma)\to\mathbb{R}$ satisfy $I(1_{\Omega})=1$, be monotone, and satisfy $I(\varphi+\psi)=I(\varphi)+I(\psi)$ for comonotonic $\varphi,\psi$. Then $\nu(A)=I(1_{A})$ is a capacity and $I(\varphi)=\int\varphi\,d\nu$ for all $\varphi$. Conversely every Choquet integral has these properties. Moreover $I$ is superadditive if and only if $\nu$ is convex.

## Expansion

- Derive positive homogeneity from comonotonic additivity on rationals and extend to reals by monotonicity.
- Write a simple function with values $a_1>\dots>a_n$ as the comonotonic sum $a_n1_\Omega+\sum_{i<n}(a_i-a_{i+1})1_{\{\varphi\ge a_i\}}$ and read off the Choquet formula. The lowest constant $a_n$ belongs to the sum; for signed functions it may be negative, for example $-1$.
- Extend to $B(\Sigma)$ using that $I$ is Lipschitz in the sup norm.
- For the convexity clause, test superadditivity on $1_A+1_B$ and conversely use that a convex capacity's Choquet integral is the minimum over its core.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Schmeidler (1986), Integral representation without additivity, Proceedings of the American Mathematical Society](https://doi.org/10.1090/s0002-9939-1986-0835875-8)
