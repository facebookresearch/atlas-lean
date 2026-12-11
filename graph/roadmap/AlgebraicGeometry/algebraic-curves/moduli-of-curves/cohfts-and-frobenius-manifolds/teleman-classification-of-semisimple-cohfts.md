# Teleman's classification theorem for semisimple cohomological field theories

Teleman's classification theorem proves that every semisimple CohFT $\Omega$ with flat unit is uniquely reconstructed from its degree-$0$ topological part $\omega$ by the action of a unique symplectic Givental $R$-matrix $R(z) \in G_+$, which for a homogeneous CohFT is completely determined by the genus-$0$ Frobenius manifold.

**Theorem (Teleman 2012).** Let $\Omega = \{\Omega_{g,n} \colon V^{\otimes n} \to H^*(\overline{\mathcal{M}}_{g,n}, \mathbb{C})\}$ be a CohFT with flat unit $\mathbf{1}$ whose degree-$0$ Frobenius algebra $\omega = (V, \eta, \bullet, \mathbf{1})$ is **semisimple**. Then:

1. **Existence and uniqueness of $R$-matrix**: there exists a unique symplectic element $R(z) = \operatorname{Id}_V + \sum_{k \ge 1} R_k z^k \in G_+$ such that, with the flat-unit translation $T_R(z) = z(\mathbf{1} - R^{-1}(z)\mathbf{1})$,

$$\Omega = R \cdot (T_R \cdot \omega)$$

in $H^*(\overline{\mathcal{M}}_{g,n}, \mathbb{C})$ for every $g, n \ge 0$ with $2g - 2 + n > 0$;
2. **Tautological membership**: in particular, every class $\Omega_{g,n}(v_1, \dots, v_n)$ of a semisimple CohFT with flat unit lies in the cohomological tautological ring $RH^*(\overline{\mathcal{M}}_{g,n})$;
3. **Homogeneous reconstruction (Givental's formula)**: if $\Omega$ is homogeneous with Euler vector field $E$ of conformal dimension $d$, then under the reciprocal loop-parameter identification $z_{\mathrm{Giv}} = z_{\mathrm{Dub}}^{-1}$ (converting Dubrovin's irregular singularity at $z_{\mathrm{Dub}} = \infty$ to Givental's expansion point $z_{\mathrm{Giv}} = 0$), $R(z)$ is the unique normalized formal asymptotic solution of Dubrovin's deformed flat connection $\widetilde{\nabla}_{\partial_z}$, equivalently determined recursively in normalized canonical frames by $[R_{m+1}, U] = (m + V) R_m$ where $U = \operatorname{diag}(u_1, \dots, u_N)$ and $V = \Psi \mu \Psi^{-1}$, so the entire higher-genus CohFT is uniquely determined by the genus-$0$ Frobenius manifold alone.

## Depends on

- [Classification of 2D topological field theories and semisimple degree-$0$ CohFTs](topological-field-theory-and-semisimple-classification.md)
- [Givental's $R$-matrix and translation actions on cohomological field theories](givental-r-matrix-and-translation-action-on-cohfts.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)

## Proof depends on

- [Classification of 2D topological field theories and semisimple degree-$0$ CohFTs](topological-field-theory-and-semisimple-classification.md)
- [Givental's $R$-matrix and translation actions on cohomological field theories](givental-r-matrix-and-translation-action-on-cohfts.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Madsen–Weiss theorem on the stable cohomology of $\mathcal{M}_g$](../tautological-ring/madsen-weiss-stable-cohomology-of-moduli-of-curves.md)

## Expansion

This landmark frontier theorem is still to be expanded into modular steps:

- construction of the moduli space of stable quotients / twisted loop action on the homological field theory associated to a semisimple Frobenius algebra and reduction to the rank-$1$ case via idempotent splitting (Teleman 2012, §2–§4);
- proof via the Madsen–Weiss theorem that the deformation complex of a rank-$1$ CohFT is controlled by $H^*(B\Gamma_\infty, \mathbb{C}) \cong \mathbb{C}[\kappa_1, \kappa_2, \dots]$, whose obstructions vanish and whose infinitesimal deformations are spanned precisely by the Lie algebra $\mathfrak{g}_+$ of Givental's twisted loop group (Teleman 2012, Theorem 1 and §6–§8);
- identification of the unique $R$-matrix of a homogeneous semisimple CohFT with the canonical fundamental solution of Dubrovin's connection (Teleman 2012, Theorem 2; Givental 2001).

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), Theorem 1 and Theorem 2, pp. 525–588, [https://doi.org/10.1007/s00222-011-0352-5](https://doi.org/10.1007/s00222-011-0352-5).
- A. B. Givental, *Gromov–Witten invariants and quantization of quadratic Hamiltonians*, Mosc. Math. J. 1 (2001), Main Theorem, pp. 551–568, [https://doi.org/10.17323/1609-4514-2001-1-4-551-568](https://doi.org/10.17323/1609-4514-2001-1-4-551-568).
- R. Pandharipande, A. Pixton, and D. Zvonkine, *Relations on $\overline{\mathcal{M}}_{g,n}$ via $3$-spin structures*, J. Amer. Math. Soc. 28 (2015), §2.3, Theorem 2.1, pp. 296–299, [https://doi.org/10.1090/S0894-0347-2014-00808-0](https://doi.org/10.1090/S0894-0347-2014-00808-0).
