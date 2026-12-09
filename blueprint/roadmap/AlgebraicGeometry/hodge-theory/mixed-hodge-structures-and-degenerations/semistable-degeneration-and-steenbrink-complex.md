# Semistable degeneration and Steenbrink's mixed Hodge complex

For a projective semistable degeneration $f : \mathcal{X} \to \Delta$ with reduced simple normal crossing central fiber $X_0$, Steenbrink's double complex $A^{\bullet,\bullet}$ built from the relative logarithmic de Rham complex realizes the limiting mixed Hodge structure on $H^k(X_\infty, \mathbb{Q})$ geometrically.

Let $\Delta = \{t \in \mathbb{C} : |t| < 1\}$ be the unit disk and $\Delta^* = \Delta \setminus \{0\}$. A **semistable degeneration** over $\Delta$ of relative dimension $n \ge 0$ is a proper flat holomorphic morphism $f : \mathcal{X} \to \Delta$ from a smooth $(n+1)$-dimensional Kähler (or projective) manifold $\mathcal{X}$ such that $f$ is smooth over $\Delta^*$ and the central fiber $X_0 = f^{-1}(0) = \bigcup_{i=1}^N D_i$ is a reduced simple normal crossing divisor in $\mathcal{X}$ (with smooth irreducible components $D_i$). Let $X_\infty = \mathcal{X}^* \times_{\Delta^*} \mathbb{H}$ denote the canonical nearby (Milnor) fiber.

1. **Relative logarithmic de Rham complex.** The quotient $\Omega^\bullet_{\mathcal{X}/\Delta}(\log X_0) = \Omega^\bullet_{\mathcal{X}}(\log X_0) / (f^* \Omega^1_\Delta(\log 0) \wedge \Omega^{\bullet-1}_{\mathcal{X}}(\log X_0))$ is a complex of locally free $\mathcal{O}_{\mathcal{X}}$-modules whose restriction to $X_0$ computes the cohomology of $X_\infty$:

$$\mathbb{H}^k\bigl(X_0, \Omega^\bullet_{\mathcal{X}/\Delta}(\log X_0) \otimes_{\mathcal{O}_{\mathcal{X}}} \mathcal{O}_{X_0}\bigr) \cong H^k(X_\infty, \mathbb{C}),$$

recovering the fiber at $0$ of Deligne's canonical extension of $R^k f_* \mathbb{C} \otimes \mathcal{O}_{\Delta^*}$.
2. **Steenbrink's double complex.** Define the double complex $A^{p,q} = \Omega^{p+q+1}_{\mathcal{X}}(\log X_0) / W_q \Omega^{p+q+1}_{\mathcal{X}}(\log X_0)$ ($p, q \ge 0$) with differentials $d' = d$ and $d''(\alpha) = \frac{df}{f} \wedge \alpha$, equipped with the Hodge filtration $F^r A^{p,q} = A^{p,q}$ for $p \ge r$ (and $0$ otherwise) and the monodromy weight filtration $W_m A^{p,q} = W_{m+2q+1} \Omega^{p+q+1}_{\mathcal{X}}(\log X_0) / W_q \Omega^{p+q+1}_{\mathcal{X}}(\log X_0)$.
3. **Steenbrink's theorem.** The simple complex $A^\bullet = \operatorname{Tot}(A^{\bullet,\bullet})$ together with its rational nearby-cycles counterpart $\psi_f \mathbb{Q}_{\mathcal{X}}$ forms a cohomological mixed Hodge complex on $X_0$ whose hypercohomology yields the limiting mixed Hodge structure $(H^k(X_\infty, \mathbb{Q}), W_\bullet(N), F_\infty^\bullet)$ of Schmid's theorem, with $E_1$-page

$${}_W E_1^{-r, k+r} = \bigoplus_{q \ge \max(0, -r)} H^{k - r - 2q}\bigl(D^{(2q+r+1)}, \mathbb{Q}\bigr)(-r - q) \Longrightarrow H^k(X_\infty, \mathbb{Q}),$$

degenerating at $E_2$.

## Depends on

- [Logarithmic de Rham complex and Poincaré residue](logarithmic-de-rham-complex-and-residue.md)
- [Deligne's cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Schmid's $\mathrm{SL}_2$-orbit theorem and limiting mixed Hodge structure](../variations-of-hodge-structure/schmid-sl2-orbit-theorem.md)

## Proof depends on

- [Logarithmic de Rham complex and Poincaré residue](logarithmic-de-rham-complex-and-residue.md)
- [Deligne's cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Schmid's $\mathrm{SL}_2$-orbit theorem and limiting mixed Hodge structure](../variations-of-hodge-structure/schmid-sl2-orbit-theorem.md)

## Sources

- J. H. M. Steenbrink, *Limits of Hodge structures*, [Invent. Math. 31 (1976), 229–257](https://doi.org/10.1007/BF01403146), §4, Theorem 4.19 and Proposition 4.22.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §11.2, Theorem 11.22 and Corollary 11.24.
- D. R. Morrison, *The Clemens–Schmid exact sequence and applications*, in *Topics in Transcendental Algebraic Geometry*, [Ann. of Math. Stud. 106, Princeton Univ. Press, 1984, pp. 101–119](https://doi.org/10.1515/9781400881659-009), §3.
