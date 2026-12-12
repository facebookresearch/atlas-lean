# Convexity and concavity of the effective reproduction number for compact operators

**Setting.** Let $(\Omega,\mathcal F,\mu)$ be a measured space with $\mu$ a $\sigma$-finite measure and $p \in [1,\infty)$. A compact operator $T$ on $L^p(\mu)$ is **diagonally symmetrizable** if there are a $\sigma$-finite measure $\mu'$ mutually absolutely continuous with respect to $\mu$ and a compact self-adjoint operator $T'$ on $L^2(\mu')$ consistent with $T$, that is, $T$ and $T'$ both map $L^p(\mu) \cap L^2(\mu')$ into itself and agree there; for finite $\Omega$ this is the [matrix notion of diagonal symmetrizability](convexity-and-concavity-of-the-effective-reproduction-number.md), with $d_i = \mu'(\{i\})$. For a compact operator $T$, let $\mathrm{p}(T)$ and $\mathrm{n}(T)$ be the numbers of its eigenvalues with positive, resp. negative, real part, counted with algebraic multiplicity. A **vaccination strategy** is a measurable $\eta : \Omega \to [0,1]$, and the effective reproduction number is $R_e(\eta) = R_e[T](\eta) = \rho(T M_\eta)$, where $M_\eta$ is multiplication by $\eta$.

Diagonal symmetrizability holds for integral operators $u \mapsto \big(x \mapsto f(x)\int k(x,y)\,g(y)\,u(y)\,\mu(dy)\big)$ with symmetric kernel $k$ and positive weights $f, g$ under integrability conditions, and if $T$ is diagonally symmetrizable then $T$ cannot be quasinilpotent: $R_0(T) = 0$ iff $T = 0$. The inertia $(\mathrm{p}(T), \mathrm{n}(T))$ of a diagonally symmetrizable compact operator $T$ is invariant under $T \mapsto M_fTM_g$ for positive bounded $f, g$ bounded away from $0$ (an instance of Sylvester's law of inertia).

**Theorem.** Let $T$ be a positive compact diagonally symmetrizable operator on $L^p(\mu)$, $p \in [1,\infty)$.

1. If $\mathrm{n}(T) = 0$, then $R_e$ is convex on $\Delta$.
2. If $\mathrm{p}(T) = 1$, then $R_e$ is concave on $\Delta$.

The [matrix theorem](convexity-and-concavity-of-the-effective-reproduction-number.md) is the special case where $\Omega$ is finite; see also [spectrum-preserving transformations and reducibility of $R_e$](spectrum-preserving-transformations-and-reducibility-of-re.md).

## Expansion

The convex case is proved for positive self-adjoint $T$ via a Rayleigh-quotient supremum representation of $R_e$, as in the matrix case; the concave case uses a dual variational formula when $T$ has exactly one positive eigenvalue. The general diagonally symmetrizable case then follows from the self-adjoint case by the spectrum- and inertia-preserving transformation $T \mapsto M_fTM_g$.

## Sources

- Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "The effective reproduction number: convexity, concavity and invariance", arXiv:2211.11862 (2022), Theorem 1.2 (stated as Theorem 4.10), Definition 4.2, Corollary 4.8, Proposition 4.9, <https://doi.org/10.48550/arXiv.2211.11862>. Published version: Journal of the European Mathematical Society 27 (2024) 3249–3274, <https://doi.org/10.4171/jems/1431>.
