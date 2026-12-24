# Injectivity precludes multiple equilibria (Craciun–Feinberg)

For a reaction network $\mathcal N$ in a continuous-flow stirred-tank reactor, with an outflow reaction for every species, let $p_{\mathcal N}(c, k)$ be the mass-action species-formation rate, a function of positive concentrations $c$ and positive rate constants $k$. The network is injective if $c \mapsto p_{\mathcal N}(c, k)$ is injective on the positive orthant for every $k$. The complexes may have nonnegative real coefficients, so that $p_{\mathcal N}$ is a generalized polynomial with real exponents; the case of natural-number coefficients is stated in the [injectivity criterion for natural-number coefficients](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/injectivity-criterion/is-injective-iff-jacobian-det-ne-zero.md) and the [coefficient criterion for natural-number coefficients](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/injectivity-criterion/is-injective-iff-coeff-jacobian-det-nonn.md), and this page concerns the remaining networks. For them, Craciun and Feinberg (2005) prove: $\mathcal N$ is injective if and only if $\det(\partial p_{\mathcal N}/\partial c\,(c, k)) \ne 0$ for all positive $c$ and $k$ (Theorem 3.1). The coefficient test concerns a sign, not only nonvanishing, so it is stated for $-\partial p_{\mathcal N}/\partial c$, the negative of the Jacobian of the species-formation rate $p_{\mathcal N}$ (their Definition 2.3 without the feed terms; their $p_{\mathcal N}$ of Definition 2.7 is its negative): $\mathcal N$ is injective if and only if all coefficients in the polynomial expansion of $\det(-\partial p_{\mathcal N}/\partial c)$ are nonnegative (Theorem 3.3). For a single species with only an outflow at rate $k$, $p_{\mathcal N}(c, k) = -kc$ is injective and $\det(-\partial p_{\mathcal N}/\partial c) = k$, while $\det(\partial p_{\mathcal N}/\partial c) = -k$ has a negative coefficient. An injective network cannot have two distinct positive equilibria for any rate constants.

## Depends on

- [Real Exponent Network](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md)
- [Complexes](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/complexes.md)
- [Reacts](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/reacts.md)
- [Mass Action Field](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/mass-action-field.md)
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [P-matrix](../../../LinearAlgebra/special-matrices/pmatrix/is-pmatrix.md)
- [Gale–Nikaido univalence theorem on a product of intervals](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/global-univalence/eq-of-eq-of-mem-pi.md)

## Expansion

- The CFSTR model with mass-action rates and an outflow reaction $S_i \to 0$ for every species $S_i$.
- The equivalence of injectivity of $\mathcal N$ with nonvanishing of $\det(\partial p_{\mathcal N}/\partial c)$ for all positive $c$ and $k$ (Theorem 3.1).
- The equivalence of injectivity of $\mathcal N$ with nonnegativity of every coefficient of $\det(-\partial p_{\mathcal N}/\partial c)$ as a polynomial in $k$ for each positive $c$ (Theorem 3.3).
- The exclusion of two distinct positive equilibria for fixed positive $k$ in an injective network.
- The separate result for networks without full outflow: at most one positive equilibrium per stoichiometric compatibility class for fixed positive $k$ under injectivity on each class.

## Sources

- G. Craciun and M. Feinberg, Multiple equilibria in complex chemical reaction networks: I. The injectivity property, SIAM J. Appl. Math. 65 (2005), 1526–1546, Theorems 3.1 and 3.3. <https://doi.org/10.1137/s0036139904440278>
