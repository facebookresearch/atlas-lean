# Product-form stationarity forces complex balance

This page concerns stochastic reaction networks with general Kelly–Whittle intensities that admit a product-form stationary measure. It asks what such a measure implies for the associated deterministic mass-action model with the same rate constants, under growth conditions on the rates of association.

**Setting.** A reaction network $\{\mathcal S, \mathcal C, \mathcal R\}$ has a set $\mathcal S$ of $m$ species, a set $\mathcal C$ of complexes and a set $\mathcal R$ of reactions $y_k \to y_k'$, where the complexes $y_k, y_k' \in \mathbb Z^m_{\ge 0}$ count the molecules of each species consumed and created, $y_{ki}$ is the $i$th entry of $y_k$, and $\kappa_k > 0$ is the rate constant of reaction $k$. Here $\mathbb Z^m_{\ge 0}$ is the set of vectors of $m$ nonnegative integers, $\mathbb R_{\ge 0}$ is the set of nonnegative real numbers, $\mathbb R^m_{\ge 0}$ is the set of vectors of $m$ nonnegative real numbers, and for vectors $u, v$ we write $u^v = \prod_i u_i^{v_i}$ with $0^0 = 1$. Its stochastic model is a continuous-time Markov chain on $\mathbb Z^m_{\ge 0}$ that jumps by $y_k' - y_k$ when reaction $k$ fires, with general (Kelly–Whittle) intensities

$$\lambda_k(x) = \kappa_k \prod_{i=1}^m \theta_i(x_i)\,\theta_i(x_i - 1)\cdots\theta_i(x_i - y_{ki} + 1),$$

where $\theta_i : \mathbb Z \to \mathbb R_{\ge 0}$ is the "rate of association" of species $i$ and $\theta_i(x) = 0$ for $x \le 0$. Mass action is $\theta_i(x) = x$. For each $i$, $\lim_{x\to\infty}\theta_i(x)$ denotes the limit of $\theta_i(x)$ as the integer $x$ grows without bound; $\lim_{x\to\infty}\theta_i(x) = \infty$ means that $\theta_i(x)$ eventually exceeds every real number, and $\lim_{x\to\infty}\theta_i(x) = 0$ means that $\theta_i(x)$ tends to zero. For $c \in \mathbb R^m_{\ge 0}$ consider the product-form measure

$$\pi(x) = \prod_{i=1}^m \frac{c_i^{x_i}}{\theta_i(1)\cdots\theta_i(x_i)}, \qquad x \in \mathbb Z^m_{\ge 0}.$$

It is stationary for the stochastic model when $\sum_k \pi(x - y_k' + y_k)\lambda_k(x - y_k' + y_k) = \pi(x)\sum_k \lambda_k(x)$ for every $x \in \mathbb Z^m_{\ge 0}$. The associated deterministic model is mass-action $\dot x = \sum_k \kappa_k x^{y_k}(y_k' - y_k)$, and a point $c$ is a complex-balanced equilibrium of it when $\sum_{k:\,y_k'=z}\kappa_k c^{y_k} = \sum_{k:\,y_k=z}\kappa_k c^{y_k}$ for every complex $z \in \mathcal C$.

**Theorem (converse).** Suppose $\lim_{x\to\infty}\theta_i(x) = \infty$ for every $i$, and that for some $c \in \mathbb R^m_{\ge 0}$ the measure $\pi$ above is stationary for the stochastic model. Then $c$ is a complex-balanced equilibrium of the associated deterministic mass-action model with the same rate constants. The same conclusion holds when each $\lim_{x\to\infty}\theta_i(x) \in \{0, \infty\}$ and $\theta_i(x) > 0$ for all large $x$.

## Depends on

- [Complex-balanced concentrations](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Expansion

Substituting $\pi$ into the stationarity equation and cancelling gives

$$\sum_{z\in\mathcal C}\Theta_z(x)\sum_{k:\,y_k'=z}c^{y_k - y_k'}\kappa_k = \sum_{z\in\mathcal C}\Theta_z(x)\sum_{k:\,y_k=z}\kappa_k, \qquad \Theta_z(x) = \prod_{i}\theta_i(x_i)\cdots\theta_i(x_i - z_i + 1).$$

When $\theta_i \to \infty$, the functions $\{\Theta_z\}_{z\in\mathcal C}$ are linearly independent; this is proved by induction on the number of species, comparing growth orders. So the coefficients match complex by complex, which is exactly complex balance. When some $\theta_i \to 0$, pass to $1/\theta_i$ and clear denominators. This extends the mass-action converse of Cappelletti and Wiuf.

## Sources

- David F. Anderson and Tung D. Nguyen, "Results on stochastic reaction networks with non-mass action kinetics", Mathematical Biosciences and Engineering 16 (2019), 2118–2140, <https://doi.org/10.3934/mbe.2019103>; numbering as in arXiv:1712.01716: Theorem 4.2 with Lemma 4.1, Corollary 1.
