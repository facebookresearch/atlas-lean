# Contribution of the distinguished fixed locus to the Hurwitz integral

Work over $\mathbb{C}$ in the setting of [localization of the Hurwitz integral to one fixed locus](localization-of-the-hurwitz-integral.md), with $g \ge 0$, $n \ge 1$ and $2g - 2 + n > 0$: $\mu = (\mu_1, \dots, \mu_n)$ is a partition of $d$, $k = d - n$ and $r = 2g - 2 + d + n$; $\mathbb{C}^*$ acts on $\mathbb{P}^1$ with weight $1$ on the tangent space at $\infty$; $F_0$ is the component of the fixed locus of $\overline{\mathcal{M}}_g(\mathbb{P}^1, d)$ whose general point is a map with one contracted component of genus $g$ over $0$ and $n$ rational tails of degrees $\mu_1, \dots, \mu_n$, totally ramified over $0$ and $\infty$; $\nu_0$ is its localization class in $[M]^{\mathrm{vir}} = \sum_l i_* \nu_l$; and $\mathrm{br}^*[p]$ is the pulled-back point class of the restricted branch morphism. Let $|\operatorname{Aut}(\mu)| = \prod_{j \ge 1} m_j(\mu)!$, where $m_j(\mu)$ is the number of parts equal to $j$; let $\psi_i$ be the cotangent line classes and $\lambda_i$ the Hodge classes on $\overline{\mathcal{M}}_{g,n}$.

**Lemma.**

$$
\int_{F_0} \mathrm{br}^*[p] \cap \nu_0 = \frac{k!\, r!}{|\operatorname{Aut}(\mu)| \prod_{i=1}^n \mu_i} \prod_{i=1}^n \frac{\mu_i^{2\mu_i}}{(\mu_i!)^2} \int_{\overline{\mathcal{M}}_{g,n}} \frac{1 - \lambda_1 + \lambda_2 - \dots + (-1)^g \lambda_g}{\prod_{i=1}^n (1 - \mu_i \psi_i)},
$$

where $\frac{1}{1 - \mu_i \psi_i} = \sum_{j \ge 0} \mu_i^j \psi_i^j$ and the integral takes the part of degree $3g - 3 + n$.

## Depends on

- [Localization of the Hurwitz integral to one fixed locus](localization-of-the-hurwitz-integral.md)
- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Inverse virtual normal Euler class of the ELSV fixed locus](inverse-virtual-normal-euler-class-for-elsv.md), with tangent weight $1$ at $0$ rather than at $\infty$; reverse the sign of the equivariant parameter when comparing the two conventions.
- [Virtual localization](../../../../../enumerative-geometry/virtual-classes/virtual-localization-sources/virtual-localization.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/lambda-classes-on-mbar-gn.md)
- [Tangent weights at the fixed branch divisor](tangent-weights-at-the-fixed-branch-divisor.md)

## Expansion

Check the source for the fixed-locus degree and the signs of the weights. Prove that the natural morphism $\gamma\colon\overline{\mathcal M}_{g,n}\to F_0$ has degree $|\operatorname{Aut}(\mu)|\prod_i\mu_i$ and compute the pullback of the inverse Euler class of the virtual normal bundle (Graber–Pandharipande). Verify that the branch morphism on $F_0$ is constant with value $p$. The restriction of $\mathrm{br}^*[p]$ alone uses the tangent weights in $L_\infty$; the normal weights in $\mathbb P^b$ enter through the imposed linear condition in the virtual class. Combine the two factors only once.

## Sources

- T. Graber and R. Vakil, [*Hodge integrals and Hurwitz numbers via virtual localization*](https://doi.org/10.1023/A:1021791611677), *Compositio Mathematica* 135 (2003). Locators refer to [arXiv:math/0003028v1](https://arxiv.org/abs/math/0003028v1), the version read: §4.1 (p. 8) for $F_0$, and §4.8 (p. 11).
