# Nonrelativistic Limit and First Relativistic Corrections of Dirac Eigenvalues

For a smooth bounded potential, the Dirac eigenvalues near $mc^2+E_0$ converge after subtracting $mc^2$ to a Schrodinger-Pauli eigenvalue $E_0$, and their $c^{-2}$ corrections are the eigenvalues of the mass-velocity, Darwin and spin-orbit operators compressed to the $E_0$ eigenspace.

Let $\hbar=1$, $m>0$, and let $V\in C^\infty(\mathbb{R}^3;\mathbb{R})$ be bounded with all derivatives bounded and $V(x)\to 0$ as $|x|\to\infty$. For $c>0$ let

$$
H(c)=c\,\boldsymbol{\alpha}\cdot p+\beta mc^2+V,\qquad p=-i\nabla,
$$

self-adjoint on $H^1(\mathbb{R}^3;\mathbb{C}^4)$, and let $H_{\mathrm{nr}}=\frac{p^2}{2m}+V$ act on $L^2(\mathbb{R}^3;\mathbb{C}^2)$. Let $E_0<0$ be an eigenvalue of $H_{\mathrm{nr}}$ of multiplicity $d$ (it is discrete since $\sigma_{\mathrm{ess}}(H_{\mathrm{nr}})=[0,\infty)$), with eigenprojector $P_0$. Define on $\operatorname{Ran}P_0$ the Pauli correction operator

$$
H_{\mathrm{BP}}=-\frac{p^4}{8m^3}+\frac{1}{8m^2}(\Delta V)+\frac{1}{4m^2}\,\boldsymbol{\sigma}\cdot(\nabla V\times p),
$$

and let $e_1\le\dots\le e_d$ be the eigenvalues of the Hermitian $d\times d$ compression $P_0H_{\mathrm{BP}}P_0$.

**Theorem.** There are $\varepsilon>0$ and $c_0>0$ such that for all $c>c_0$, the operator $H(c)-mc^2$ has exactly $d$ eigenvalues, counted with multiplicity, in $(E_0-\varepsilon,E_0+\varepsilon)$. They can be labeled as $E_1(c),\dots,E_d(c)$ so that each is a real-analytic function of $1/c$ near $1/c=0$ and

$$
E_j(c)=E_0+\frac{e_j}{c^2}+o\Big(\frac{1}{c^2}\Big)\qquad(c\to\infty).
$$

## Context

This theorem underlies the Breit-Pauli hierarchy used to interpret relativistic effects in chemistry: mass-velocity, Darwin and spin-orbit terms arise as the exact first-order coefficients of the Dirac eigenvalues in $1/c^2$, and the theorem shows they are not artifacts of a formal expansion.

## Depends on

None.

## Proof depends on

None.

## Expansion

After a unitary scaling separating upper and lower components, the resolvent of $H(c)-mc^2$ near $z\in\mathbb{C}\setminus\mathbb{R}$ becomes a holomorphic function of $1/c$ whose value at $1/c=0$ is the resolvent of $H_{\mathrm{nr}}$ on the upper components and zero on the lower ones. Analytic perturbation theory of Kato-Rellich type for the Riesz projector around $E_0$ then gives $d$ eigenvalues depending analytically on $1/c$. The first-order coefficient in $1/c$ vanishes, and the $c^{-2}$ coefficients are the eigenvalues of the reduced operator obtained by expanding the Schur complement $V+c^2\boldsymbol{\sigma}\cdot p\,(2mc^2+E-V)^{-1}\boldsymbol{\sigma}\cdot p$ to order $c^{-2}$ and symmetrizing with the normalization of the lower component, which produces $H_{\mathrm{BP}}$. Prerequisites are holomorphic families of type (A) and their Riesz projectors, the Schur complement reduction of block operators, and the identity $(\boldsymbol{\sigma}\cdot a)(\boldsymbol{\sigma}\cdot b)=a\cdot b+i\boldsymbol{\sigma}\cdot(a\times b)$.

## Sources

- [B. Thaller, The Dirac Equation, Springer-Verlag (1992), Ch. 6 (Nonrelativistic Limit)](https://doi.org/10.1007/978-3-662-02753-0)
