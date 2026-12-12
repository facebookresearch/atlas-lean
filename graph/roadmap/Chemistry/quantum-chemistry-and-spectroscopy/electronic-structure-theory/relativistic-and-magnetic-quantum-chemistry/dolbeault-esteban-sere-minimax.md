# Dolbeault-Esteban-Sere Minimax Principle for Dirac Eigenvalues

For a self-adjoint operator split by an orthogonal decomposition $\mathcal{H}=\mathcal{H}_+\oplus\mathcal{H}_-$ whose negative part has energy at most $a$, the eigenvalues above $a$ and below the essential spectrum are given by a min-max of the Rayleigh quotient over $V\oplus\mathcal{H}_-$ with $V\subset\mathcal{H}_+$.

Let $A$ be a self-adjoint operator on a Hilbert space $\mathcal{H}$ with domain $D(A)$, and let $\mathcal{H}=\mathcal{H}_+\oplus\mathcal{H}_-$ be an orthogonal decomposition with orthogonal projectors $\Lambda_\pm$. Let $F\subset D(A)$ be a core for $A$ with $\Lambda_\pm F\subset F$, and write $F_\pm=\Lambda_\pm F$. Assume

$$
a:=\sup_{x_-\in F_-\setminus\{0\}}\frac{\langle x_-,Ax_-\rangle}{\|x_-\|^2}<+\infty .
$$

For $k\ge 1$ define

$$
c_k:=\inf_{\substack{V\subset F_+\ \text{subspace}\\ \dim V=k}}\ \sup_{x\in (V\oplus F_-)\setminus\{0\}}\frac{\langle x,Ax\rangle}{\|x\|^2},
$$

and let $b:=\inf\big(\sigma_{\mathrm{ess}}(A)\cap(a,+\infty)\big)$, with $b=+\infty$ if this set is empty.

**Theorem.** If $c_1>a$, then for every $k\ge 1$: if $A$ has at least $k$ eigenvalues in $(a,b)$, counted with multiplicity, then $c_k$ equals the $k$-th of them in increasing order; otherwise $c_k=b$. Moreover $c_k\to b$ as $k\to\infty$.

**Application.** Let $D_\nu$ be the distinguished self-adjoint realization of $-i\boldsymbol{\alpha}\cdot\nabla+\beta-\nu/|x|$ on $L^2(\mathbb{R}^3;\mathbb{C}^4)$ with $0<\nu<1$, take $F=C_c^\infty(\mathbb{R}^3;\mathbb{C}^4)$ and let $\Lambda_+$ keep the upper two spinor components and $\Lambda_-$ the lower two. Then $a\le -1<c_1$ and $b=1$, so the eigenvalues of $D_\nu$ in $(-1,1)$ are exactly the numbers $c_k$ below $1$.

## Context

Variational Dirac computations in finite bases can collapse to spurious negative-energy states. This min-max principle, which makes Talman's prescription rigorous, shows that maximizing over lower components and minimizing over upper components recovers the true bound-state energies of relativistic one-electron atoms.

## Depends on

None.

## Proof depends on

None.

## Expansion

For fixed $x_+\in F_+$ one maximizes the Rayleigh quotient over $x_-$; the condition $c_1>a$ makes the quadratic form $\langle x,(A-\lambda)x\rangle$ strictly concave in $x_-$ for $\lambda>a$, so the maximizer exists in the form closure and defines a reduced quadratic form $q_\lambda(x_+)$ on $\mathcal{H}_+$. One shows that $q_\lambda$ is closable, decreasing in $\lambda$, and that $\lambda$ is an eigenvalue of $A$ in $(a,b)$ of multiplicity $m$ exactly when $0$ is an eigenvalue of multiplicity $m$ of the operator associated with $q_\lambda$. Applying the ordinary Courant-Fischer principle to $q_\lambda$ and a monotone fixed-point argument in $\lambda$ yields $c_k=\lambda_k$. Prerequisites are the Courant-Fischer min-max principle for semibounded forms, closability of the reduced Schur-complement form, and Hardy-type estimates verifying $c_1>a$ for the Dirac-Coulomb operator.

## Sources

- [J. Dolbeault, M. J. Esteban and E. Sere, On the eigenvalues of operators with gaps. Application to Dirac operators, J. Funct. Anal. 174 (2000) 208-226](https://doi.org/10.1006/jfan.1999.3542)
