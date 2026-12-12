# Looijenga's vanishing theorem and Faber's socle theorem for $R^*(\mathcal{M}_g)$

For every genus $g \ge 2$, the tautological ring $R^*(\mathcal{M}_g)$ of the open moduli space of smooth curves vanishes in all codimensions strictly greater than $g - 2$, and its top codimension piece $R^{g-2}(\mathcal{M}_g)$ is $1$-dimensional, spanned by $\kappa_{g-2}$.

Specifically, for all $g \ge 2$:

1. **Looijenga's vanishing theorem**: $R^k(\mathcal{M}_g) = 0$ for all $k > g - 2$, and every monomial in $\kappa_1, \dots, \kappa_{g-2}$ of degree $g - 2$ is a rational multiple of $\kappa_{g-2}$ (more generally, on the $n$-fold universal curve $\mathcal{C}_g^n$, $R^k(\mathcal{C}_g^n) = 0$ for $k > g - 2 + n$ and $\dim_{\mathbb{Q}} R^{g-2+n}(\mathcal{C}_g^n) \le 1$);
2. **Faber's socle non-vanishing theorem**: $\kappa_{g-2} \ne 0$ in $R^{g-2}(\mathcal{M}_g)$ (equivalently, $\lambda_{g-1}\lambda_g \ne 0$ in $R^{2g-1}(\overline{\mathcal{M}}_g)$), established by the exact positive top intersection evaluation

$$\int_{\overline{\mathcal{M}}_g} \kappa_{g-2} \lambda_{g-1} \lambda_g = \frac{|B_{2g}|}{2^{2g-1} (2g - 1)!! \cdot 2g} > 0,$$

giving $\frac{1}{2880}$ at $g = 2$, $\frac{1}{120960}$ at $g = 3$, and $\frac{1}{3225600}$ at $g = 4$, and proving $\dim_{\mathbb{Q}} R^{g-2}(\mathcal{M}_g) = 1$.

## Depends on

- [The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Proof depends on

- [The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Mumford's relation $c(\mathbb{E}) c(\mathbb{E}^\vee) = 1$ and tautological membership of $\lambda_k$](mumford-relation-for-lambda-classes.md)

## Expansion

This node is still to be broken down into dedicated sub-results:

- Looijenga's construction of the finite-type affine cover of $\mathcal{C}_g^n$ via Weierstrass/meromorphic function strata and proof that $R^k(\mathcal{C}_g^n) = 0$ for $k > g - 2 + n$ (Looijenga 1995, Theorem 1.1; Faber 1999, Theorem 1);
- Graber–Vakil's / Faber–Pandharipande's relative-maps proof of the $k > g - 2$ vanishing and socle generation (Graber–Vakil 2005);
- Faber's explicit evaluation of $\int_{\overline{\mathcal{M}}_g} \lambda_{g-1} \lambda_g \kappa_{g-2} = \frac{|B_{2g}|}{2^{2g-1}(2g-1)!!\, 2g}$ using Mumford's relation and the Hodge-integral evaluation on $\overline{\mathcal{M}}_g$ (Faber 1999, Theorem 2; Faber–Pandharipande 2000).

## Sources

- E. Looijenga, *On the tautological ring of $\mathcal{M}_g$*, Invent. Math. 121 (1995), Theorem 1.1, pp. 411–419, [https://doi.org/10.1007/BF01884306](https://doi.org/10.1007/BF01884306).
- C. Faber, *A conjectural description of the tautological ring of the moduli space of curves*, in *Moduli of Curves and Abelian Varieties*, Aspects of Mathematics E33, Vieweg, 1999, Theorem 1 and Theorem 2, pp. 109–129, [https://doi.org/10.1007/978-3-322-90172-9_6](https://doi.org/10.1007/978-3-322-90172-9_6).
- T. Graber and R. Vakil, *Relative virtual localization and vanishing of tautological classes on moduli spaces of curves*, Duke Math. J. 130 (2005), Theorem 1.1, pp. 1–37, [https://doi.org/10.1215/S0012-7094-05-13011-3](https://doi.org/10.1215/S0012-7094-05-13011-3).
