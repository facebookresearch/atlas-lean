# Mumford's relation $c(\mathbb{E}) c(\mathbb{E}^\vee) = 1$ and tautological membership of $\lambda_k$

In $A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ ($2g - 2 + n > 0$), the total Chern class of the Hodge bundle satisfies Mumford's relation $c(\mathbb{E}) c(\mathbb{E}^\vee) = 1$, forcing $\lambda_g^2 = 0$ for every $g \ge 1$ and placing every $\lambda_k$ in the tautological ring $R^k(\overline{\mathcal{M}}_{g,n})$.

Since $\operatorname{ch}_m(\mathbb{E}^\vee) = (-1)^m \operatorname{ch}_m(\mathbb{E})$ and Mumford's Grothendieck–Riemann–Roch formula gives $\operatorname{ch}_{2k}(\mathbb{E}) = 0$ for all $k \ge 1$, the Chern character of $\mathbb{E} \oplus \mathbb{E}^\vee$ satisfies

$$\operatorname{ch}(\mathbb{E} \oplus \mathbb{E}^\vee) = \operatorname{ch}(\mathbb{E}) + \operatorname{ch}(\mathbb{E}^\vee) = 2g + 0 \in A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q}).$$

Applying Newton's identities relating elementary symmetric polynomials (Chern classes) to power sums (Chern characters) yields:

1. **Mumford's relation**:

$$c(\mathbb{E}) \cdot c(\mathbb{E}^\vee) = \left(1 + \lambda_1 + \dots + \lambda_g\right)\left(1 - \lambda_1 + \dots + (-1)^g \lambda_g\right) = 1 \in A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q});$$

2. **Vanishing of top square**: taking the degree-$2g$ component gives $(-1)^g \lambda_g^2 = 0$, hence $\lambda_g^2 = 0$ for all $g \ge 1$;
3. **Tautological membership**: because every $\operatorname{ch}_{2k-1}(\mathbb{E})$ lies in $R^{2k-1}(\overline{\mathcal{M}}_{g,n})$ by Mumford's GRR formula and decorated-strata generation, Newton's identities express every $\lambda_k$ as a polynomial in $\operatorname{ch}_{2j-1}(\mathbb{E})$, so $\lambda_k \in R^k(\overline{\mathcal{M}}_{g,n})$ for all $k \ge 0$.

## Depends on

- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$](tautological-ring-of-mbar-gn.md)

## Proof depends on

- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Mumford's Grothendieck–Riemann–Roch formula for $\operatorname{ch}(\mathbb{E})$](mumford-grr-formula-for-hodge-bundle.md)
- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)

## Sources

- D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry, Vol. II*, Birkhäuser, 1983, §5, Corollary 5.11, pp. 305–307, [https://doi.org/10.1007/978-1-4757-9286-7_12](https://doi.org/10.1007/978-1-4757-9286-7_12).
- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), §1.1, pp. 177–178, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
