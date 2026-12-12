# Faber's conjectures and intersection-number formula for $R^*(\mathcal{M}_g)$

Faber's 1999 framework for $R^*(\mathcal{M}_g)$ ($g \ge 2$) comprises two proved structural theorems — generation by $\kappa_1, \dots, \kappa_{\lfloor g/3 \rfloor}$ and the closed intersection-number formula — alongside the open Gorenstein Poincaré duality conjecture.

For every genus $g \ge 2$:

1. **Generation and low-degree freeness (proved)**: $R^*(\mathcal{M}_g)$ is generated as a $\mathbb{Q}$-algebra by $\kappa_1, \dots, \kappa_{\lfloor g/3 \rfloor}$ (Morita 2003; Ionel 2005, Theorem 1.5), and there are no polynomial relations among $\kappa_1, \dots, \kappa_{\lfloor g/3 \rfloor}$ in degrees $\le \lfloor g/3 \rfloor$ (by the Madsen–Weiss theorem and Harer stability);
2. **Faber's intersection-number theorem (proved)**: for all $n \ge 1$ and positive integers $d_1, \dots, d_n \ge 1$ with $\sum_{i=1}^n d_i = g - 2 + n$,

$$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} \lambda_{g-1} \lambda_g = \frac{(2g - 3 + n)!\,(2g - 1)!!}{(2g - 1)!\,\prod_{i=1}^n (2d_i - 1)!!} \int_{\overline{\mathcal{M}}_g} \kappa_{g-2} \lambda_{g-1} \lambda_g$$

(proved by Liu–Xu 2009, Theorem 1.2);
3. **Faber's Gorenstein conjecture (open problem)**: Faber conjectured that the multiplication pairing

$$R^k(\mathcal{M}_g) \times R^{g-2-k}(\mathcal{M}_g) \longrightarrow R^{g-2}(\mathcal{M}_g) \cong \mathbb{Q}$$

is nondegenerate for every $0 \le k \le g - 2$. By contrast, the analogous Gorenstein property for $R^*(\overline{\mathcal{M}}_{g,n})$ fails in general (Petersen–Tommasi 2014 proved failure for $R^*(\overline{\mathcal{M}}_{2,20})$).

## Depends on

- [Looijenga's vanishing theorem and Faber's socle theorem for $R^*(\mathcal{M}_g)$](looijenga-vanishing-and-faber-socle-theorem.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)

## Proof depends on

- [Looijenga's vanishing theorem and Faber's socle theorem for $R^*(\mathcal{M}_g)$](looijenga-vanishing-and-faber-socle-theorem.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Madsen–Weiss theorem on the stable cohomology of $\mathcal{M}_g$](madsen-weiss-stable-cohomology-of-moduli-of-curves.md)

## Sources

- C. Faber, *A conjectural description of the tautological ring of the moduli space of curves*, in *Moduli of Curves and Abelian Varieties*, Vieweg, 1999, Conjecture 1, pp. 109–129, [https://doi.org/10.1007/978-3-322-90172-9_6](https://doi.org/10.1007/978-3-322-90172-9_6).
- E.-N. Ionel, *Relations in the tautological ring of $\mathcal{M}_g$*, Duke Math. J. 129 (2005), Theorem 1.5, pp. 157–186, [https://doi.org/10.1215/s0012-7094-04-12916-1](https://doi.org/10.1215/s0012-7094-04-12916-1).
- K. Liu and H. Xu, *A proof of the Faber intersection number conjecture*, J. Differential Geom. 83 (2009), Theorem 1.2, pp. 313–335, [https://doi.org/10.4310/jdg/1261495334](https://doi.org/10.4310/jdg/1261495334).
- D. Petersen and O. Tommasi, *The Gorenstein conjecture fails for the tautological ring of $\overline{\mathcal{M}}_{2,n}$*, Invent. Math. 196 (2014), Theorem 1.1, pp. 139–161, [https://doi.org/10.1007/s00222-013-0466-z](https://doi.org/10.1007/s00222-013-0466-z).
