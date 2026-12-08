# Discounted transform of a regular affine process by enlarging the state space

Let $X = (Y, Z)$ be a conservative [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with
[admissible parameters](admissible-parameters-of-an-affine-process.md) $(a, \alpha, b, \beta, 0, 0, m, \mu)$, let $\ell \in \mathbb{R}$ and $\lambda = (\lambda_Y, \lambda_Z) \in \mathbb{R}^m \times \mathbb{R}^n$, $L(x) = \ell + \langle\lambda, x\rangle$, and
$R^r_t = r + \int_0^tL(X_s)\,ds$ for $r \in \mathbb{R}$. Let $X' = (Y', Z', R')$ be the regular affine process on $D \times \mathbb{R}$ with admissible parameters
$a' = \begin{pmatrix}a & 0\\ 0 & 0\end{pmatrix}$, $\alpha'_i = \begin{pmatrix}\alpha_i & 0\\ 0 & 0\end{pmatrix}$ ($i \in I$), $b' = (b, \ell)$, $\beta' = \begin{pmatrix}\beta & 0\\ \lambda^\top & 0\end{pmatrix}$, $c' = 0$, $\gamma' = 0$, $m'(d\xi, d\rho) = m(d\xi)\,\delta_0(d\rho)$ and
$\mu'_i(d\xi, d\rho) = \mu_i(d\xi)\,\delta_0(d\rho)$, which exists by the [characterization of regular affine processes](characterization-of-regular-affine-processes.md), with laws $\mathbb P'^{(x,r)}$ and exponents $\phi'$, $\psi' = (\psi'_Y, \psi'_Z, \psi'_R)$.
Then for every $(x, r) \in D \times \mathbb{R}$ the law of $(X, R^r)$ under $\mathbb P^x$ is $\mathbb P'^{(x,r)}$, and in particular

$$
\mathbb E^x\bigl[e^{qR^r_t}f_u(X_t)\bigr] = e^{\phi'(t, u, q) + \langle\psi'_Y(t, u, q), y\rangle + \langle\psi'_Z(t, u, q), z\rangle + qr}\qquad\text{for all } t \ge 0,\ u \in \mathcal U,\ q \in i\mathbb{R},
$$

with $x = (y, z)$, where $\psi'_R(t, u, q) = q$, $\psi'_Z(t, u, q)$ $= e^{\beta_Zt}w + q\int_0^te^{\beta_Z(t-s)}\lambda_Z\,ds$, and $\phi'$, $\psi'_Y$ solve
$\phi'(t, u, q)$ $= \int_0^tF(\psi'_Y(s, u, q), \psi'_Z(s, u, q))\,ds + t\ell q$ and $\psi'_Y(t, u, q)$ $= v + \int_0^tR^Y(\psi'_Y(s, u, q), \psi'_Z(s, u, q))\,ds + t\lambda_Yq$ (with $\psi'_Y(0, u, q) = v$).

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Characterization of regular affine processes](characterization-of-regular-affine-processes.md)

## Proof depends on

- [Semimartingale characteristics of a regular affine process](semimartingale-characteristics-of-a-regular-affine-process.md)

## Proof outline

The source proves this as Proposition 11.2: the generator of $X'$ on $C^2_c(D \times \mathbb{R})$ is $A^\sharp f(x, r) + L(x)\partial_rf(x, r)$; the process $(X, R^r)$ is a semimartingale with
characteristics $((B, R), \operatorname{diag}(C, 0), \nu \times \delta_0)$; and the converse part of the linked theorem identifies its law. A proof must establish the generator
formula for $X'$ from the characterization with these parameters, the characteristics of $(X, R^r)$, and the Riccati formulas above from the generalized Riccati equations of $X'$
(variation of constants for $\psi'_Z$), as pages of their own or derived arguments. The extension to $q = -1$, the discounted price, is not claimed; the source gives conditions in its
Theorem 2.16(ii).

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 11 (set-up and Section 11.2, (11.5)–(11.8)) and Proposition 11.2. Read in the publisher's open-access copy (Project Euclid). The initial term $v$ in the integral equation for $\psi'_Y$ corrects equation (11.7) as printed (which omits $v$ despite $\psi'_Y(0, u, q) = v$).
