# Stationary vectors polynomial in the rates

This page asks how the stationary distribution of a stochastic reaction network on a finite irreducible component depends on the rate constants. It treats the case where the transition intensities are linear in these constants.

**Setting.** Let $\mathcal{G}$ be a stochastic reaction network on species $S_1, \dots, S_n$ with reaction set $\mathcal{R}$. Its rate constants are $\kappa = (\kappa_{\nu \to \nu'})_{\nu \to \nu' \in \mathcal{R}} \in \mathbb{R}^{\mathcal{R}}_{>0}$. A reaction $\nu \to \nu'$ moves the state $x \in \mathbb{Z}_{\ge 0}^n$ to $x + \nu' - \nu$ with transition intensity $\lambda_{\nu \to \nu'}(x)$. The state space decomposes into finite irreducible, positive recurrent components $\Gamma_l$, for example the dilated simplices $\Gamma_l = \{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\}$. Each $\Gamma_l$ has a stationary distribution $\pi_l$ that is positive on $\Gamma_l$.

An *unnormalized stationary vector* on $\Gamma_l$ is a vector $h_l(\kappa) \in \mathbb{R}^{\Gamma_l}_{>0}$ with $\pi_l = h_l(\kappa) / \sum_{x \in \Gamma_l} h_l(\kappa)(x)$. Equivalently, it is a positive solution $h$ of the master equation $\sum_{\nu \to \nu'} h(x+\nu-\nu')\,\lambda_{\nu \to \nu'}(x+\nu-\nu') = h(x) \sum_{\nu \to \nu'} \lambda_{\nu \to \nu'}(x)$ for all $x \in \Gamma_l$.

**Lemma.** Assume that every transition intensity is linear in the rate constants $\kappa_{\nu \to \nu'}$. Then each unnormalized stationary vector $h_l(\kappa)$ can be chosen as a vector of homogeneous polynomials in $\kappa$ with positive coefficients.

## Proof sketch

Under linear kinetics the generator restricted to $\Gamma_l$ has rank $|\Gamma_l| - 1$ over $\mathbb{R}(\kappa)$, so its kernel is spanned by a polynomial vector (the matrix-tree form).

## Sources

- Beatriz Pascual-Escudero and Linard Hoessly, "An Algebraic Approach to Product-form Stationary Distributions for Some Reaction Networks", *SIAM Journal on Applied Dynamical Systems* 21 (2022), 588–615, <https://doi.org/10.1137/21m1401498>. Preprint version: arXiv:2012.03227 (2020), Section 3.2 (Expressing the solution set as a kernel), <https://doi.org/10.48550/arXiv.2012.03227>.
