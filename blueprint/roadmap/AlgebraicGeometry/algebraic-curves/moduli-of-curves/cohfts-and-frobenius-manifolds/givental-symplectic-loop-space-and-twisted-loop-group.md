# Givental's symplectic loop space and twisted loop group

Givental's symplectic formalism equips the formal Laurent loop space $\mathcal{H} = V((z^{-1}))$ with a residue symplectic form $\Omega(f, g) = \operatorname{Res}_{z=0} \eta(f(-z), g(z))\,dz$ and defines the twisted loop group $\mathcal{L}^{(2)}\operatorname{GL}(V)$ of upper-triangular symplectic series $R(z) \in \operatorname{Id} + z\operatorname{End}(V)\llbracket z \rrbracket$.

Let $(V, \eta)$ be a finite-dimensional complex vector space with nondegenerate symmetric bilinear pairing $\eta$. Define:

1. **Givental's symplectic vector space**: $\mathcal{H} := V((z^{-1}))$ (or $V\llbracket z, z^{-1}\rrbracket$ in the formal setting) with the symplectic pairing

$$\Omega(f, g) := \operatorname{Res}_{z = 0} \eta\bigl(f(-z), g(z)\bigr)\, dz,$$

together with the canonical Lagrangian polarization $\mathcal{H} = \mathcal{H}_+ \oplus \mathcal{H}_-$ where $\mathcal{H}_+ := V[z]$ (or $V\llbracket z \rrbracket$) and $\mathcal{H}_- := z^{-1} V\llbracket z^{-1} \rrbracket$;
2. **Upper-triangular twisted loop group** $G_+$: the group of formal power series $R(z) = \operatorname{Id}_V + \sum_{k \ge 1} R_k z^k \in \operatorname{End}(V)\llbracket z \rrbracket$ satisfying the **symplectic condition**

$$R(z) \, R^*(-z) = \operatorname{Id}_V,$$

where $R^*(z)$ is the adjoint of $R(z)$ with respect to $\eta$ ($\eta(R(z)u, v) = \eta(u, R^*(z)v)$). Equivalently, $R(z) = \exp\bigl(\sum_{k \ge 1} r_k z^k\bigr)$ where $r_k \in \operatorname{End}(V)$ is $\eta$-self-adjoint for odd $k$ and $\eta$-skew-adjoint for even $k$.

Every $R \in G_+$ determines a symmetric bivector-valued formal power series (the **Givental edge propagator**)

$$V_R(z, w) := \frac{\eta^{-1} - R^{-1}(z)\, \eta^{-1}\, (R^{-1}(w))^T}{z + w} \in (V \otimes V)\llbracket z, w \rrbracket,$$

which has no pole along $z + w = 0$ precisely because $R^{-1}(z) \eta^{-1} (R^{-1}(-z))^T = \eta^{-1}$ by the symplectic condition.

## Depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)

## Proof depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)

## Sources

- A. B. Givental, *Gromov–Witten invariants and quantization of quadratic Hamiltonians*, Mosc. Math. J. 1 (2001), §1–§2, pp. 551–568, [https://doi.org/10.17323/1609-4514-2001-1-4-551-568](https://doi.org/10.17323/1609-4514-2001-1-4-551-568).
- A. B. Givental, *Symplectic geometry of Frobenius structures*, in *Frobenius Manifolds*, Aspects of Mathematics E36, Vieweg, 2004, §1–§2, pp. 91–112, [https://doi.org/10.1007/978-3-322-80236-1_4](https://doi.org/10.1007/978-3-322-80236-1_4).
- R. Pandharipande, A. Pixton, and D. Zvonkine, *Relations on $\overline{\mathcal{M}}_{g,n}$ via $3$-spin structures*, J. Amer. Math. Soc. 28 (2015), §2.1, pp. 291–295, [https://doi.org/10.1090/S0894-0347-2014-00808-0](https://doi.org/10.1090/S0894-0347-2014-00808-0).
