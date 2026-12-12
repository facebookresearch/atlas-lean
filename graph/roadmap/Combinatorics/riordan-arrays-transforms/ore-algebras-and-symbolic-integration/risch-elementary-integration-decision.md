# Risch's decision procedure for integration of elementary functions

For a purely transcendental elementary differential tower $F = K(x)(\theta_1, \dots, \theta_m)$ over a computable constant field $K$ of characteristic $0$, it is decidable whether $f \in F$ has an elementary antiderivative, and when one exists the Risch algorithm computes it.

Let $K$ be a computable field of characteristic $0$ (with effective arithmetic, polynomial factorization, and linear independence over $\mathbb{Q}$ in $\overline{K}$), and let

$$
K(x) = F_0 \subset F_1 = F_0(\theta_1) \subset \cdots \subset F_m = F_{m - 1}(\theta_m) = F
$$

be a **purely transcendental elementary tower** with constant field $C_F = K$, where each $\theta_i$ is transcendental over $F_{i - 1}$ and either logarithmic ($D\theta_i = Du_i/u_i$, $u_i \in F_{i-1}^\times$) or exponential ($D\theta_i / \theta_i = Du_i$, $u_i \in F_{i-1}$).

**Risch's Decision Theorem (1969–1970; Bronstein 2005):** Given $f \in F$, it is decidable whether $f$ admits an elementary antiderivative over $\overline{K} F$, and whenever one exists, the recursive Risch algorithm computes explicit $v_0 \in F$, constants $c_1, \dots, c_s \in \overline{K}$, and $u_1, \dots, u_s \in (\overline{K} F)^\times$ satisfying $f = D(v_0) + \sum_{i=1}^{s} c_i D(u_i)/u_i$. At each tower level $F_i = F_{i - 1}(\theta_i)$, the decision reduces via generalized Hermite reduction, Rothstein–Trager logarithmic integration for the normal part, and either recursive integration plus the **limited-integration problem** in $F_{i - 1}$ (logarithmic case) or the **Risch differential equation** $D(y) + w y = v$ over $F_{i - 1}$ (exponential case).

## Expansion

This frontier decision procedure should be expanded following Bronstein (2005), Chapters 5–9, and Risch (1969, 1970):

1. **Monomial derivations and normal/special polynomials:** Define normal and special polynomials in $F_{i-1}[\theta_i]$ for a monomial derivation $D(\theta_i) \in F_{i-1}[\theta_i]$ and prove generalized Hermite reduction splitting $f = D(g) + h_{\text{norm}} + h_{\text{spec}}$ (Bronstein, §5.3).
2. **Rothstein–Trager residue reduction in $F_{i-1}(\theta_i)$:** Prove the generalized Rothstein–Trager resultant criterion characterizing when the normal part integrates logarithmically without introducing new constants (Bronstein, §5.6).
3. **Logarithmic limited integration, exponential step, and Risch differential equation:** Formalize the limited-integration solver ($f = D(v_0) + \sum c_j D(w_j)/w_j$ for prescribed $w_j \in F_{i-1}^\times$; Bronstein, §7.1), the decision procedure for the Risch differential equation $D(y) + w y = v$ (denominator bounding, degree bounding, and recursive descent to $F_{i-1}$; Bronstein, Chapter 6), and the logarithmic and exponential integration steps (Bronstein, §5.8–§5.9).
4. **Risch structure theorem and algebraic extensions:** Separate the Risch structure theorem (detecting algebraic dependencies among logs/exps to enforce pure transcendence) and the algebraic-curve extension (Trager 1984 / Bronstein 1990 torsion-divisor decision on Jacobians, which requires decidable divisor-order testing over the constant field).

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-structure-theorem.md)
- [Liouville's theorem when the constants of the extension are algebraic over those of the base](liouville-structure-theorem-over-algebraic-constants.md)

## Proof depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Hermite reduction for rational function integration](hermite-reduction-rational-integration.md)
- [Rothstein–Trager and Lazard–Rioboo–Trager logarithmic integration theorem](rothstein-trager-logarithmic-integration.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-structure-theorem.md)
- [Liouville's theorem when the constants of the extension are algebraic over those of the base](liouville-structure-theorem-over-algebraic-constants.md)

## Sources

- R. H. Risch, "The problem of integration in finite terms," *Trans. Amer. Math. Soc.* 139 (1969), 167–189, <https://doi.org/10.1090/S0002-9947-1969-0237477-8>.
- R. H. Risch, "The solution of the problem of integration in finite terms," *Bull. Amer. Math. Soc.* 76 (1970), 605–608, <https://doi.org/10.1090/S0002-9904-1970-12454-5>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapters 5–9, <https://doi.org/10.1007/b138171>.
