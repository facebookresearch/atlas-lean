# Off-diagonal decay of the local FBI transfer kernel

For each integer $d\ge1$ and real number $\ell>1$, let $F:U\to U'$ be an $\ell$-hyperbolic contact diffeomorphism of open subsets of the Euclidean open unit ball in $\mathbb R^{2d+1}$, and let $g:U\to\mathbb C$ be smooth with compact support in $U$. Write $y=(y_0,y^\perp)$ with $y^\perp\in\mathbb R^{2d}$, and let $F_\perp(y)$ be the last $2d$ coordinates of $F(y)$. Use Euclidean norms and write $\langle s\rangle=(1+s^2)^{1/2}$ for real $s$. For $x,z\in\mathbb R^{2d}$ and covectors $\xi=(\xi_0,\xi^\perp)$ and $\eta=(\eta_0,\eta^\perp)$ in $(\mathbb R^{2d+1})^*$, consider the oscillatory integral used to estimate the local FBI transfer kernel in Tsujii’s §6.1, with Tsujii’s frequency bracket replaced by the comparable bracket just defined:

$$
I(x,\xi;z,\eta)=\int_U g(y)\exp\!\left(i(\xi(y)-\eta(F(y)))-\tfrac12\langle\xi_0\rangle\|x-y^\perp\|^2-\tfrac12\langle\eta_0\rangle\|F_\perp(y)-z\|^2\right)\,dy.
$$

This replacement changes only the constant in the integration-by-parts estimate. For every $\rho>0$ there is a constant $C_\rho$, depending only on $d,F,g,\rho$, such that, uniformly in $x,z,\xi,\eta$,

$$
|I(x,\xi;z,\eta)|\le C_\rho\int_{\operatorname{supp}g}\kappa(x,\xi;z,\eta;y)^{-\rho}\,dy,
$$

where $dy$ is Lebesgue measure, $(DF_y)^*$ denotes the dual map, and

$$
\kappa(x,\xi;z,\eta;y)=\langle\xi_0-\eta_0\rangle\,\big\langle\langle\xi_0\rangle^{1/2}\|x-y^\perp\|\big\rangle\,\big\langle\langle\eta_0\rangle^{1/2}\|F_\perp(y)-z\|\big\rangle\,\left\langle\frac{\|\xi-(DF_y)^*\eta\|}{\langle\|\eta\|\rangle^{1/2}}\right\rangle.
$$

## Depends on

- [Local hyperbolic contact diffeomorphisms](local-hyperbolic-contact-map.md)

## Proof depends on

None.

## Sources

- M. Tsujii, "Contact Anosov flows and the Fourier–Bros–Iagolnitzer transform", Ergodic Theory Dynam. Systems 32 (2012), 2083–2118, doi:10.1017/S0143385711000605, arXiv:1010.0396v3, §6.1, equation (25), Lemma 6.1, and Remark 6.2.
