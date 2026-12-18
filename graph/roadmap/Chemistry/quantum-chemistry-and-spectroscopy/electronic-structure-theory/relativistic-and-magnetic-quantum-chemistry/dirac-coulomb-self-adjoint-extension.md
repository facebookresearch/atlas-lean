# Distinguished Self-Adjoint Extension of the Dirac-Coulomb Operator

The Dirac operator with Coulomb potential $-\nu/|x|$ is essentially self-adjoint on smooth spinors for $\nu\le\sqrt{3}/2$, and for every $\nu<1$ it has a unique self-adjoint extension with domain inside $H^{1/2}$, whose essential spectrum is $(-\infty,-1]\cup[1,\infty)$.

Use units $\hbar=m=c=1$, let $D_0=-i\boldsymbol{\alpha}\cdot\nabla+\beta$ on $L^2(\mathbb{R}^3;\mathbb{C}^4)$ with domain $H^1(\mathbb{R}^3;\mathbb{C}^4)$, and for $\nu\ge 0$ (physically $\nu=Z\alpha$) let

$$
D_\nu=D_0-\frac{\nu}{|x|}
$$

act on $C_c^\infty(\mathbb{R}^3;\mathbb{C}^4)$; it is symmetric there because $|x|^{-1}\varphi\in L^2$ for every such $\varphi$.

**Theorem.**

1. If $0\le\nu\le\sqrt{3}/2$, then $D_\nu$ is essentially self-adjoint on $C_c^\infty(\mathbb{R}^3;\mathbb{C}^4)$.
2. If $0\le\nu<1$, there is exactly one self-adjoint operator $H_\nu$ extending $D_\nu|_{C_c^\infty(\mathbb{R}^3;\mathbb{C}^4)}$ whose domain satisfies $D(H_\nu)\subset H^{1/2}(\mathbb{R}^3;\mathbb{C}^4)$.
3. For this extension, $\sigma_{\mathrm{ess}}(H_\nu)=(-\infty,-1]\cup[1,\infty)=\sigma_{\mathrm{ess}}(D_0)$.

## Context

Relativistic quantum chemistry needs a canonical one-electron Coulomb Hamiltonian for every element up to $Z\approx 137$. Beyond $\nu=\sqrt{3}/2$ (about $Z=118$) there are infinitely many self-adjoint extensions, and this result singles out the physically correct one, whose eigenvalues are the Sommerfeld fine-structure energies.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 follows from separation into partial waves: on each channel the radial operator is limit point at the origin precisely when $\kappa^2-\nu^2\ge 1/4$ for all angular quantum numbers $\kappa=\pm1,\pm2,\dots$, and the worst channel $|\kappa|=1$ gives $\nu\le\sqrt{3}/2$. For part 2 one uses the quadratic-form method: Kato's inequality $|x|^{-1}\le\frac{\pi}{2}|\nabla|$ is not enough, so one shows instead that $|x|^{-1/2}(D_0-z)^{-1}|x|^{-1/2}$ has norm below $1/\nu$ for suitable $z$ in the gap, which defines the resolvent of $H_\nu$ by a convergent Neumann series mapping into $H^{1/2}$, and uniqueness follows because any two such extensions have resolvents satisfying the same identity. Part 3 follows from compactness of the resolvent difference. Prerequisites are the partial-wave reduction of Dirac operators, Weyl's limit point/limit circle criterion for radial Dirac systems, sharp weighted resolvent bounds for $D_0$, and Weyl's theorem on invariance of the essential spectrum under relatively compact resolvent perturbations.

## Sources

- [G. Nenciu, Self-adjointness and invariance of the essential spectrum for Dirac operators defined as quadratic forms, Commun. Math. Phys. 48 (1976) 235-247](https://doi.org/10.1007/BF01617872)
