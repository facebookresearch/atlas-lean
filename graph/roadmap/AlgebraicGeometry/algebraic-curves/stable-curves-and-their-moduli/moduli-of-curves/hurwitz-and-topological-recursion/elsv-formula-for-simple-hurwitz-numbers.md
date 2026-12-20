# The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula

The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula expresses every simple Hurwitz number $H_{g;\mu}^{\mathrm{lab}}$ ($2g - 2 + n > 0$) as an explicit combinatorial prefactor multiplied by a linear Hodge integral over $\overline{\mathcal{M}}_{g,n}$.

**Theorem (Ekedahl–Lando–Shapiro–Vainshtein 2001; Graber–Vakil 2003).** Let $g \ge 0$, $n \ge 1$ satisfy $2g - 2 + n > 0$, let $\mu = (\mu_1, \dots, \mu_n) \in \mathbb{Z}_{>0}^n$ with $d = \sum_{i=1}^n \mu_i$, and let $r = 2g - 2 + d + n$ be the number of simple branch points. Then the connected simple Hurwitz number with labeled preimages over $\infty$ equals

$$H_{g;\mu}^{\mathrm{lab}} = |\operatorname{Aut}(\mu)| \, h_{g;\mu} = r! \prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!} \int_{\overline{\mathcal{M}}_{g,n}} \frac{1 - \lambda_1 + \lambda_2 - \dots + (-1)^g \lambda_g}{\prod_{i=1}^n (1 - \mu_i \psi_i)},$$

where $\frac{1}{1 - \mu_i \psi_i} = \sum_{k \ge 0} \mu_i^k \psi_i^k$ and the integral selects the top-degree component of codimension $3g - 3 + n$.

In particular, for fixed $(g, n)$ with $2g - 2 + n > 0$, the ratio $H_{g;\mu}^{\mathrm{lab}} \big/ \bigl(r! \prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!}\bigr)$ is a symmetric polynomial in $(\mu_1, \dots, \mu_n)$ of total degree $3g - 3 + n$ whose top-degree homogeneous part is $\sum_{\sum d_i = 3g - 3 + n} \langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \prod_{i=1}^n \mu_i^{d_i}$ and whose lowest-degree homogeneous part (degree $2g - 3 + n$) computes $(-1)^g \int_{\overline{\mathcal{M}}_{g,n}} \lambda_g \prod \psi_i^{d_i}$.

**Verified checks against direct $S_d$ monodromy counts:**

- $g = 0, \mu = (1, 1, 1), r = 4$: $4! \cdot 1^3 \cdot \int_{\overline{\mathcal{M}}_{0,3}} 1 = 24$;
- $g = 0, \mu = (2, 1, 1), r = 5$: $5! \cdot \frac{2^2}{2!} \cdot 1 = 240$;
- $g = 1, \mu = (2), r = 3$: $3! \cdot \frac{2^2}{2!} \cdot \int_{\overline{\mathcal{M}}_{1,1}} (2\psi_1 - \lambda_1) = 12 \cdot \frac{1}{24} = \frac{1}{2}$;
- $g = 1, \mu = (1, 1), r = 4$: $4! \cdot 1^2 \cdot \int_{\overline{\mathcal{M}}_{1,2}} (\psi_1^2 + \psi_1\psi_2 + \psi_2^2 - \lambda_1(\psi_1 + \psi_2)) = 24 \cdot (\frac{3}{24} - \frac{2}{24}) = 1$.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/lambda-classes-on-mbar-gn.md)
- [Branch Model](../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/branch-model.md)

## Expansion

This landmark theorem is still to be expanded into modular steps:

- construction of the branch morphism $\mathrm{br} \colon \overline{\mathcal{M}}_{g}(\mathbb{P}^1, \mu) \to \mathbb{P}^r$ from the moduli space of relative/rubber stable maps to $\mathbb{P}^1$ with profile $\mu$ over $\infty$ (Graber–Vakil 2003, §2);
- $\mathbb{C}^*$-equivariant virtual localization on the space of stable maps to $\mathbb{P}^1$ computing the degree of the branch morphism as a sum over bipartite localization graphs (Graber–Vakil 2003, §3–§4);
- cancellation of non-trivial fixed-locus contributions and identification of the surviving unique graph contribution with the linear Hodge integral $\int_{\overline{\mathcal{M}}_{g,n}} c(\mathbb{E}^\vee) / \prod (1 - \mu_i \psi_i)$ (Graber–Vakil 2003, Theorem 1.1; Ekedahl–Lando–Shapiro–Vainshtein 2001, Theorem 1.1).

## Sources

- T. Ekedahl, S. Lando, M. Shapiro, and A. Vainshtein, *Hurwitz numbers and intersections on moduli spaces of curves*, Invent. Math. 146 (2001), Theorem 1.1, pp. 297–327, [https://doi.org/10.1007/s002220100164](https://doi.org/10.1007/s002220100164).
- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, Compositio Math. 135 (2003), Theorem 1.1, pp. 25–36, [https://doi.org/10.1023/a:1021791611677](https://doi.org/10.1023/a:1021791611677).
