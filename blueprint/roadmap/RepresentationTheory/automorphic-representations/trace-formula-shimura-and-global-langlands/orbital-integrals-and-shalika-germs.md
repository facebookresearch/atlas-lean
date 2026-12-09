# Orbital integrals, stable orbital integrals, and Shalika germ expansion

For a regular semisimple element $\gamma$ of a reductive group $G(F)$ over a local field $F$ and $f \in C_c^\infty(G(F))$, the orbital integral $O_\gamma(f)$ integrates $f$ over the conjugacy class of $\gamma$; summing over stable conjugacy gives $SO_\gamma(f)$, and near unipotent elements $O_\gamma(f)$ admits Shalika's germ expansion.

Let $F$ be a local field of characteristic $0$ (non-archimedean or archimedean) and let $\mathbf{G}$ be a connected reductive algebraic group over $F$ with $G = \mathbf{G}(F)$. An element $\gamma \in G$ is **regular semisimple** if the identity component $G_\gamma = \mathbf{G}_\gamma(F)$ of its centralizer is a maximal torus of $\mathbf{G}$; then $G_\gamma$ is unimodular and the conjugacy orbit $G_\gamma \backslash G$ is closed in $G$. Fix compatible Haar measures $dg$ on $G$ and $dt$ on $G_\gamma$, inducing an invariant quotient measure $dg/dt$ on $G_\gamma \backslash G$.

**Definition (Orbital, stable orbital, and $\kappa$-orbital integrals).**

1. **Orbital integral.** For $f \in C_c^\infty(G)$ and regular semisimple $\gamma \in G$, the **orbital integral** of $f$ at $\gamma$ is

    $$O_\gamma(f) = \int_{G_\gamma \backslash G} f(g^{-1}\gamma g)\,\frac{dg}{dt}.$$

    Because the orbit is closed and $f$ is compactly supported, the integral converges absolutely and defines a $G$-invariant distribution on $G$.
2. **Stable and $\kappa$-orbital integrals.** Two regular semisimple elements $\gamma, \gamma' \in G$ are **stably conjugate** ($\gamma' \sim_{\mathrm{st}} \gamma$) if they are conjugate in $\mathbf{G}(\bar{F})$ (with the refined condition that the conjugating element $h$ satisfies $h^{-1}\sigma(h) \in \mathbf{G}_\gamma^0(\bar{F})$ for all $\sigma \in \Gamma_F$). Over a local field of characteristic $0$, the set $\mathcal{D}(\gamma)$ of $G$-conjugacy classes inside the stable conjugacy class of $\gamma$ is finite and embeds into $\ker(H^1(F, \mathbf{G}_\gamma) \to H^1(F, \mathbf{G}))$. Since this kernel is a pointed set inside the finite abelian group $H^1(F, \mathbf{G}_\gamma)$, for a character $\kappa$ of the abelian Langlands–Shelstad group $\mathfrak{K}(\mathbf{G}_\gamma)$ (trivial for $\kappa = 1$), the **$\kappa$-orbital integral** and **stable orbital integral** are

    $$O_\gamma^\kappa(f) = \sum_{\gamma' \in \mathcal{D}(\gamma)} \langle \kappa, \mathrm{inv}(\gamma, \gamma') \rangle\,O_{\gamma'}(f), \qquad SO_\gamma(f) = O_\gamma^1(f) = \sum_{\gamma' \in \mathcal{D}(\gamma)} O_{\gamma'}(f).$$

3. **Shalika germ expansion (non-archimedean $F$).** Let $\mathcal{U}$ be the finite set of unipotent conjugacy classes of $G$, and for each $u \in \mathcal{U}$ let $O_u(f)$ be its Rao-normalized unipotent orbital integral. For every maximal torus $T \subset G$, there exist unique germs at $1$ of locally constant functions $\Gamma_u$ on $T^{\mathrm{reg}}$ (the **Shalika germs**), independent of $f$, such that for every $f \in C_c^\infty(G)$ there is a neighbourhood $V_f$ of $1$ in $T$ on which

    $$O_t(f) = \sum_{u \in \mathcal{U}} \Gamma_u(t)\,O_u(f) \qquad \text{for all } t \in V_f \cap T^{\mathrm{reg}}.$$

Boundary condition: every semisimple conjugacy orbit $G_\gamma \backslash G$ is closed in $G$, and regularity of $\gamma$ ensures that $G_\gamma^0$ is a maximal torus; non-semisimple (unipotent) orbits are generally not closed and require Rao's theorem to prove convergence of $O_u(f)$.

## Depends on

- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for connected reductive groups over local fields and their rational points
- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth compactly supported test functions $C_c^\infty(G(F))$
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for invariant quotient measures on $G_\gamma \backslash G$

## Proof depends on

- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for closedness of regular semisimple orbits and Galois cohomology of maximal tori
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for existence and convergence of invariant integrals on closed homogeneous spaces

## Sources

- J. A. Shalika, "A theorem on semi-simple p-adic groups", Ann. of Math. (2) 95 (1972), 226–242, Theorem 2.1.1 ([DOI](https://doi.org/10.2307/1970798)).
- R. E. Kottwitz, "Harmonic analysis on reductive p-adic groups and Lie algebras", in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS, 2005, pp. 393–522, §17–§19 ([Clay](https://www.claymath.org/publications/harmonic-analysis-the-trace-formula-and-shimura-varieties/)).
- R. P. Langlands and D. Shelstad, "On the definition of transfer factors", Math. Ann. 278 (1987), 219–271, §1 ([DOI](https://doi.org/10.1007/BF01458070)).
