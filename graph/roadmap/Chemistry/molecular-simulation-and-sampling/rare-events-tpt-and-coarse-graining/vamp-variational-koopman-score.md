# VAMP Variational Principle for Non-Reversible Markov Processes

For a possibly non-reversible Markov process with compact Koopman operator between weighted $L^2$ spaces, the sum of the $r$-th powers of the leading singular values is a maximum over orthonormal families, so canonical correlation estimates from finite bases are lower bounds.

Let $(X_t)$ be a time-homogeneous Markov process on a measurable space $E$, fix a lag $\tau>0$ and a time $t$, and let $\rho_0$ and $\rho_1$ be the laws of $X_t$ and $X_{t+\tau}$. The Koopman operator $\mathcal K_\tau g(x)=\mathbb E[g(X_{t+\tau})\mid X_t=x]$ maps $L^2(\rho_1)$ to $L^2(\rho_0)$ with norm $1$; assume it is compact, with singular value decomposition $\mathcal K_\tau g=\sum_i\sigma_i\langle g,\psi_i\rangle_{\rho_1}\varphi_i$, where $1=\sigma_1\ge\sigma_2\ge\dots\ge0$, $\varphi_1=\psi_1=1$, and $(\varphi_i)$, $(\psi_i)$ are orthonormal in $L^2(\rho_0)$ and $L^2(\rho_1)$. Fix $m\ge1$ and a real $r\ge1$, and define the VAMP-$r$ score $R_r=\sum_{i=1}^m\sigma_i^r$.

(i) $R_r$ equals the maximum of $\sum_{i=1}^m|\langle f_i,\mathcal K_\tau g_i\rangle_{\rho_0}|^r$ over orthonormal $f_1,\dots,f_m$ in $L^2(\rho_0)$ and orthonormal $g_1,\dots,g_m$ in $L^2(\rho_1)$, attained at $f_i=\varphi_i$, $g_i=\psi_i$.

(ii) Let $\chi^0=(\chi^0_1,\dots,\chi^0_{n_0})$ and $\chi^1=(\chi^1_1,\dots,\chi^1_{n_1})$ be linearly independent families in $L^2(\rho_0)$ and $L^2(\rho_1)$, with

$$
C_{00}=\mathbb E[\chi^0(X_t)\chi^0(X_t)^{\mathsf T}],\quad C_{11}=\mathbb E[\chi^1(X_{t+\tau})\chi^1(X_{t+\tau})^{\mathsf T}],\quad C_{01}=\mathbb E[\chi^0(X_t)\chi^1(X_{t+\tau})^{\mathsf T}],
$$

and let $\hat\sigma_1\ge\hat\sigma_2\ge\dots$ be the singular values of $C_{00}^{-1/2}C_{01}C_{11}^{-1/2}$ (the canonical correlations). Then $\hat\sigma_i\le\sigma_i$ for every $i\le\min(n_0,n_1)$, hence $\sum_{i=1}^m\hat\sigma_i^r\le R_r$ for $m\le\min(n_0,n_1)$, with equality when $\mathrm{span}(\chi^0)\supseteq\mathrm{span}(\varphi_1,\dots,\varphi_m)$ and $\mathrm{span}(\chi^1)\supseteq\mathrm{span}(\psi_1,\dots,\psi_m)$.

## Context

The VAMP score extends the variational approach for slow molecular kinetics to non-equilibrium and non-reversible dynamics, and it is the training objective of VAMPnets and related deep-learning estimators of kinetic models. It gives a basis-independent criterion for comparing models of molecular time series.

## Depends on

None.

## Proof depends on

None.

## Expansion

Boundedness with norm one follows from Jensen's inequality for conditional expectations, and the constants give $\sigma_1=1$. For (i), the matrix $G_{il}=\langle f_i,\mathcal K_\tau g_l\rangle$ is the matrix of the compression of $\mathcal K_\tau$ between the spans of the two families, whose singular values are at most $\sigma_i$; the diagonal of any matrix is weakly majorized in absolute value by its singular values, and $s\mapsto s^r$ is convex and increasing for $r\ge1$, which gives the inequality, with equality at the singular functions. For (ii), the tower property of conditional expectation gives $\langle a\cdot\chi^0,\mathcal K_\tau(b\cdot\chi^1)\rangle_{\rho_0}=a^{\mathsf T}C_{01}b$, so $C_{00}^{-1/2}C_{01}C_{11}^{-1/2}$ is the matrix of the compression in orthonormal coordinates, and the singular values of a compression do not exceed those of the operator. Prerequisites: singular value decomposition of compact operators between Hilbert spaces, Weyl and Ky Fan majorization inequalities, and Karamata's inequality for convex functions.

## Sources

- H. Wu, F. Noe, Variational approach for learning Markov processes from time series data, J. Nonlinear Sci. 30 (2020) 23-66. [doi:10.1007/s00332-019-09567-y](https://doi.org/10.1007/s00332-019-09567-y)
