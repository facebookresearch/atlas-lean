# Givental's $R$-matrix and translation actions on cohomological field theories

Givental's $R$-matrix action and translation action transform any CohFT $\Omega$ on $(V, \eta)$ into a new CohFT via explicit sums over stable graphs $\Gamma \in G_{g,n}$ decorated by $R^{-1}(\psi)$ on legs, edge propagators $V_R(\psi', \psi'')$ on edges, and dilaton shifts $T(\psi)$ on forgotten markings.

Let $\Omega$ be a CohFT on $(V, \eta)$, let $R(z) = \operatorname{Id}_V + \sum_{k \ge 1} R_k z^k \in G_+$, and let $T(z) = \sum_{k \ge 2} T_k z^k \in z^2 V\llbracket z \rrbracket$.

1. **Translation action $T \cdot \Omega$**: for every $2g - 2 + n > 0$,

$$(T \cdot \Omega)_{g,n}(v_1, \dots, v_n) := \sum_{m \ge 0} \frac{1}{m!} (\pi_m)_* \Omega_{g,n+m}\bigl(v_1, \dots, v_n, T(\psi_{n+1}), \dots, T(\psi_{n+m})\bigr),$$

where $\pi_m \colon \overline{\mathcal{M}}_{g,n+m} \to \overline{\mathcal{M}}_{g,n}$ forgets the last $m$ markings (the sum is finite because $T(z) \in z^2 V\llbracket z \rrbracket$ increases codimension by at least $1$ per extra marking after pushforward);
2. **$R$-matrix action $R \cdot \Omega$**: for every $2g - 2 + n > 0$,

$$(R \cdot \Omega)_{g,n}(v_1, \dots, v_n) := \sum_{\Gamma \in G_{g,n}} \frac{1}{|\operatorname{Aut}(\Gamma)|} (\xi_\Gamma)_* \left( \prod_{x \in V(\Gamma)} \Omega_{g(x), n(x)} \right) \left( \bigotimes_{l=1}^n R^{-1}(\psi_l) v_l \;\otimes\; \bigotimes_{e=(h,h') \in E(\Gamma)} V_R(\psi_h, \psi_{h'}) \right).$$

**Properties (Pandharipande–Pixton–Zvonkine 2015, Proposition 2.2).** Both actions preserve the Kontsevich–Manin CohFT axioms and form left group actions ($R_1 \cdot (R_2 \cdot \Omega) = (R_1 R_2) \cdot \Omega$ and $T_1 \cdot (T_2 \cdot \Omega) = (T_1 + T_2) \cdot \Omega$). Moreover, when $\Omega$ has flat unit $\mathbf{1}$, combining the $R$-action with the compatible **flat-unit translation** $T_R(z) := z(\mathbf{1} - R^{-1}(z)\mathbf{1}) \in z^2 V\llbracket z \rrbracket$ via $\widehat{R} \cdot \Omega := R \cdot (T_R \cdot \Omega)$ (with $T_R$ applied prior to $R$, or equivalently $T'_R(z) = z(R(z)\mathbf{1} - \mathbf{1})$ afterward) preserves the flat unit $\mathbf{1}$ and preserves the degree-$0$ topological part $\omega$.

## Depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Givental's symplectic loop space and twisted loop group](givental-symplectic-loop-space-and-twisted-loop-group.md)
- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](../tautological-ring/decorated-strata-additive-generators.md)

## Proof depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Givental's symplectic loop space and twisted loop group](givental-symplectic-loop-space-and-twisted-loop-group.md)
- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](../tautological-ring/decorated-strata-additive-generators.md)

## Sources

- A. B. Givental, *Gromov–Witten invariants and quantization of quadratic Hamiltonians*, Mosc. Math. J. 1 (2001), §1–§4, pp. 551–568, [https://doi.org/10.17323/1609-4514-2001-1-4-551-568](https://doi.org/10.17323/1609-4514-2001-1-4-551-568).
- R. Pandharipande, A. Pixton, and D. Zvonkine, *Relations on $\overline{\mathcal{M}}_{g,n}$ via $3$-spin structures*, J. Amer. Math. Soc. 28 (2015), §2.1–§2.3, Proposition 2.2 and Theorem 2.1, pp. 291–299, [https://doi.org/10.1090/S0894-0347-2014-00808-0](https://doi.org/10.1090/S0894-0347-2014-00808-0).
