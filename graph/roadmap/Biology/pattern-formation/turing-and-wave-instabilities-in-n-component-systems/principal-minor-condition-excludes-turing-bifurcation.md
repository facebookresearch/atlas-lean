# A sign condition on principal minors excludes Turing bifurcation

Consider the $n$-component reaction–diffusion system $\partial_t u = D \nabla^2 u + f(u)$ with diagonal diffusion matrix $D = \operatorname{diag}(D_1, \dots, D_n)$, $D_i \ge 0$, and a homogeneous equilibrium $P$, $f(P) = 0$, that is stable without diffusion: every eigenvalue of $J = J_u f(P)$ has negative real part. In the linearization at $P$, a Fourier mode with $|k|^2 = \mu > 0$ evolves under $J - \mu D$. A **Turing (neutral) mode** is a $\mu > 0$ at which $0$ is an eigenvalue of $J - \mu D$, i.e. $\det(J - \mu D) = 0$; a **wave (neutral) mode** is a $\mu > 0$ at which $J - \mu D$ has eigenvalues $\pm i\omega$ with $\omega \ne 0$ real; a **growing mode** is a $\mu > 0$ at which $J - \mu D$ has an eigenvalue with positive real part. Eigenvalues are the complex eigenvalues of the real matrix. For an increasing word $(i_1 < \dots < i_k)$, $M_{i_1 \dots i_k}$ is the principal minor of $J$ on rows and columns $i_1, \dots, i_k$.

**Theorem.** Suppose $(-1)^k M_{i_1 \dots i_k} \ge 0$ for every $k = 1, \dots, n-1$ and every increasing word $(i_1, \dots, i_k)$. Then for every diagonal $D \ge 0$ and every $\mu > 0$:

1. $(-1)^n \det(J - \mu D) > 0$;
2. hence $0$ is not an eigenvalue of $J - \mu D$: there is no Turing neutral mode, so for no choice of diffusion rates does a real eigenvalue reach or cross $0$, and $P$ cannot undergo a Turing bifurcation;
3. any growing mode arises only after a wave neutral mode: if $J - \mu D$ has an eigenvalue with positive real part, then there are $\nu$ with $0 < \nu < \mu$ and a real $\omega \ne 0$ such that $\pm i\omega$ are eigenvalues of $J - \nu D$.

## Remarks

The source's claims beyond the statement above.

**The source's version.** Villar-Sepúlveda and Champneys state their Theorem 1 as follows: for $P$ an equilibrium of (1) that is stable when diffusion is absent, if $(-1)^kM_{i_1i_2\dots i_k}\ge0$ for every $k=1,2,\dots,n-1$ and all increasing words $i_1,i_2,\dots,i_k$, then $P$ cannot undergo a Turing bifurcation in the full system (1) (Section 2). Its proof looks for $\mu>0$ with $\det(J_uf(P)-\mu D)=0$, their (6), and concludes that, under $(-1)^kM_{i_1i_2\dots i_k}\ge0$ for every $1\le k\le n-1$, whatever the increasing word $i_1,i_2,\dots,i_k$, the coefficients of the polynomial (6) all share one sign, so that (6) has no positive real root whatever the diffusion constants, and no diffusion matrix $D$ lets $P$ admit a Turing bifurcation (Section 2, proof of Theorem 1). They add that the theorem concerns Turing bifurcations only and leaves wave instabilities aside (Section 2).

## Sources

- E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39. <https://doi.org/10.1007/s00285-023-01870-3> (PMCID: PMC9884266) Section 2, Definition 1, Lemma 4 and Theorem 1 with its proof.
