# Convexity and concavity of the effective reproduction number for compact operators

**Setting.** Let $(\Omega,\mathcal F,\mu)$ be a measured space with $\mu$ a $\sigma$-finite measure and $p \in [1,\infty)$. Let $\Delta$ be the set of $[0,1]$-valued measurable functions on $\Omega$, functions agreeing $\mu$-a.e. identified. A compact operator $T$ on $L^p(\mu)$ is **diagonally symmetrizable** if there are a $\sigma$-finite measure $\mu'$ mutually absolutely continuous with respect to $\mu$ and a compact self-adjoint operator $T'$ on $L^2(\mu')$ consistent with $T$, that is, $T$ and $T'$ both map $L^p(\mu) \cap L^2(\mu')$ into itself and agree there; for finite $\Omega$ this is the [matrix notion of diagonal symmetrizability](convexity-and-concavity-of-the-effective-reproduction-number.md), with $d_i = \mu'(\{i\})$. For a compact operator $T$, let $\mathrm{p}(T)$ and $\mathrm{n}(T)$ be the numbers of its eigenvalues with positive, resp. negative, real part, counted with algebraic multiplicity. For a positive compact operator $T$, the effective reproduction number function is $R_e(\eta) = R_e[T](\eta) = \rho(T M_\eta)$ for $\eta \in \Delta$ (see [spectrum-preserving transformations of $R_e$](spectrum-preserving-transformations-of-re.md) for the precise definition), and $R_0(T) = \rho(T) = R_e[T](\mathbf 1)$.

**Theorem.** Let $T$ be a positive compact diagonally symmetrizable operator on $L^p(\mu)$, $p \in [1,\infty)$.

1. If $\mathrm{n}(T) = 0$, then $R_e$ is convex on $\Delta$.
2. If $\mathrm{p}(T) = 1$, then $R_e$ is concave on $\Delta$.

The [matrix theorem](convexity-and-concavity-of-the-effective-reproduction-number.md) is the special case where $\Omega$ is finite.

## Remarks

The source's claims beyond the statement above. "Let $p \in (1,+\infty)$ and $q$ its conjugate, $k$ be a symmetric kernel on $\Omega^2$, and $f, g$ be two positive measurable functions on $\Omega$ such that [two integrability conditions hold]. Then, the integral operator $T: u \mapsto \big(x \mapsto f(x)\int k(x,y)\,g(y)\,u(y)\,\mu(dy)\big)$ on $L^p(\mu)$ is compact positive and diagonally symmetrizable" (arXiv:2211.11862, Proposition 4.4). "If $T$ is diagonally symmetrizable, then its spectrum is real, and $T$ cannot be quasi-nilpotent: $R_0(T) = 0$ if and only if $T = 0$" (arXiv:2211.11862, Corollary 4.8). "Let $T$ be a compact diagonally symmetrizable operator on $L^p(\mu)$ ... Let $f, g$ be positive bounded measurable functions defined on $\Omega$ which are also bounded away from $0$. Then the compact operator $M_fTM_g$ on $L^p(\mu)$ is diagonally symmetrizable with the same inertia as $T$: $\mathrm p(T) = \mathrm p(M_fTM_g)$ and $\mathrm n(T) = \mathrm n(M_fTM_g)$" (arXiv:2211.11862, Proposition 4.9, an instance of Sylvester's inertia theorem).

## Expansion

The convex case is proved for a positive self-adjoint $T$ on $L^2(\mu)$: writing $T = Q^2$ for self-adjoint positive semidefinite $Q$, $R_e[T](\eta) = \rho(QM_\eta Q)$, and the Courant–Fischer–Weyl min-max principle gives this as a supremum over $u \ne 0$ of $\langle u, QM_\eta Qu\rangle/\langle u,u\rangle$, linear in $\eta$, hence convex. The concave case, for self-adjoint $T$ with $\mathrm p(T) = 1$, is proved by a second-derivative computation: along a segment $\eta_\alpha = (1-\alpha)\eta_0 + \alpha\eta_1$ with $\eta_0, \eta_1$ bounded away from $0$, $T_\alpha = TM_{\eta_\alpha}$ has simple top eigenvalue $R(\alpha) = R_e(\eta_\alpha)$ depending analytically on $\alpha$ (Proposition 4.9 with $f = 1$, $g = \eta_\alpha$, keeps $\mathrm p(T_\alpha) = 1$), and expanding the resolvent at that eigenvalue shows its second derivative is nonpositive, giving concavity along every segment. The general diagonally symmetrizable case reduces to the self-adjoint case: $T$ and its associated self-adjoint operator $T'$ are consistent, so they have the same $\mathrm{Spec}$ and $R_e$ on $\Delta$.

## Sources

- Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "The effective reproduction number: convexity, concavity and invariance", arXiv:2211.11862 (2022), Theorem 1.2 (stated as Theorem 4.10), Definition 4.2, Proposition 4.4, Corollary 4.8, Proposition 4.9, Sections 4.3-4.4, <https://doi.org/10.48550/arXiv.2211.11862>. Published version: Journal of the European Mathematical Society 27 (2024) 3249–3274, <https://doi.org/10.4171/jems/1431>.
