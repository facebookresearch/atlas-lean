# Desvillettes-Fellner-Tang theorem: complex-balanced reaction-diffusion systems converge exponentially to equilibrium

Reaction-diffusion systems built from complex-balanced mass-action networks converge exponentially fast to their unique positive equilibrium in each compatibility class when the class contains no boundary equilibrium.

Let a mass-action reaction network with species $S_1,\dots,S_n$ be complex balanced, and consider $\partial_tc_i-d_i\Delta c_i=R_i(c)$ on a bounded smooth domain $\Omega$ with homogeneous Neumann conditions, $d_i>0$ and nonnegative initial data with finite entropy. Conservation laws fix a compatibility class, which by the Horn-Jackson theorem contains a unique positive complex-balanced equilibrium $c_\infty$. Assume this class contains no boundary equilibrium, and let $E(c)=\sum_i\int(c_i\log(c_i/c_{i,\infty})-c_i+c_{i,\infty})$.

**Theorem (Desvillettes, Fellner and Tang, 2017).** Under the hypotheses above, there are explicit constants $C,\lambda>0$ such that every renormalized solution satisfies:

$$
E(c(t))\le C\,E(c_0)\,e^{-\lambda t},\qquad \sum_{i=1}^{n}\|c_i(t)-c_{i,\infty}\|_{L^{1}(\Omega)}^{2}\le C\,e^{-\lambda t}.
$$

The key step is a constructive entropy-entropy dissipation inequality for complex-balanced systems; the absence of boundary equilibria is needed, and the source discusses networks where it can be verified.

## Depends on

None.

## Proof depends on

- [Horn–Jackson: one equilibrium per compatibility class](../../../../Biology/systems-biology/reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)
- [Csiszár–Kullback–Pinsker inequality for strictly positive distributions](../../../../InformationTheory/information-inequalities/csiszar-kullback-pinsker.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Complex-balanced networks and the Horn-Jackson relative entropy.
2. Entropy dissipation for reaction-diffusion with complex balance.
3. Constructive entropy-entropy dissipation inequality, excluding boundary equilibria.
4. Exponential convergence of renormalized solutions and the $L^1$ bound.

## Sources

- [L. Desvillettes, K. Fellner and B. Q. Tang, *Trend to equilibrium for reaction-diffusion systems arising from complex balanced chemical reaction networks*, SIAM Journal on Mathematical Analysis 49(4) (2017), 2666-2709.](https://doi.org/10.1137/16M1073935)
