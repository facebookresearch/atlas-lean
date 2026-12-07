# Kelly–Whittle summability and non-explosivity

This page concerns stochastic reaction networks with general Kelly–Whittle intensities whose associated deterministic mass-action model is complex balanced. It asks whether the product-form stationary measure of such a model can be normalized, and whether the Markov chain can explode.

**Setting.** A reaction network $\{\mathcal S, \mathcal C, \mathcal R\}$ has a set $\mathcal S$ of $m$ species, a set $\mathcal C$ of complexes and a set $\mathcal R$ of reactions $y_k \to y_k'$, where the complexes $y_k, y_k' \in \mathbb Z^m_{\ge 0}$ count the molecules of each species consumed and created, $y_{ki}$ is the $i$th entry of $y_k$, and $\kappa_k > 0$ is the rate constant of reaction $k$. Here $\mathbb Z^m_{\ge 0}$ is the set of vectors of $m$ nonnegative integers, $\mathbb R_{\ge 0}$ is the set of nonnegative real numbers, $\mathbb R^m_{>0}$ is the set of vectors of $m$ positive real numbers, and for vectors $u, v$ we write $u^v = \prod_i u_i^{v_i}$ with $0^0 = 1$. Its stochastic model is a continuous-time Markov chain on $\mathbb Z^m_{\ge 0}$ that jumps by $y_k' - y_k$ when reaction $k$ fires, with general (Kelly–Whittle) intensities

$$\lambda_k(x) = \kappa_k \prod_{i=1}^m \theta_i(x_i)\,\theta_i(x_i - 1)\cdots\theta_i(x_i - y_{ki} + 1),$$

where $\theta_i : \mathbb Z \to \mathbb R_{\ge 0}$ is the "rate of association" of species $i$, $\theta_i(x) = 0$ for $x \le 0$ and $\theta_i(x) > 0$ for $x \ge 1$ (needed for the product-form measure below to be defined). Mass action is $\theta_i(x) = x$. For each $i$, $\lim_{x\to\infty}\theta_i(x)$ denotes the limit of $\theta_i(x)$ as the integer $x$ grows without bound, and $\lim_{x\to\infty}\theta_i(x) = \infty$ means that $\theta_i(x)$ eventually exceeds every real number. The associated deterministic model is mass-action $\dot x = \sum_k \kappa_k x^{y_k}(y_k' - y_k)$. A point $c$ is a complex-balanced equilibrium of it, and the system is complex balanced, when $\sum_{k:\,y_k'=z}\kappa_k c^{y_k} = \sum_{k:\,y_k=z}\kappa_k c^{y_k}$ for every complex $z \in \mathcal C$. If it has a complex-balanced equilibrium $c$, the stochastic model has the product-form stationary measure

$$\pi(x) = \prod_{i=1}^m \frac{c_i^{x_i}}{\theta_i(1)\cdots\theta_i(x_i)}, \qquad x \in \mathbb Z^m_{\ge 0}.$$

A stationary distribution is a stationary measure with total mass one. The stochastic model is non-explosive when, from every initial state, it makes only finitely many jumps in every bounded time interval.

**Theorem (normalizability and non-explosivity).** Suppose the associated mass-action system is complex balanced with equilibrium $c \in \mathbb R^m_{>0}$ and $\lim_{x\to\infty}\theta_i(x) = \infty$ for every $i$. Then $\pi$ is summable over $\mathbb Z^m_{\ge 0}$, so a stationary distribution exists, and the stochastic model is non-explosive.

## Depends on

- [Non-explosivity of complex-balanced stochastic reaction networks](../non-explosivity-of-complex-balanced-stochastic-reaction-networks.md)
- [Complex-balanced concentrations](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Expansion

Summability factorizes over species, and the ratio test gives $c_i/\theta_i(x+1) \to 0$. Non-explosivity follows from the criterion $\sum_x \pi(x)\sum_k\lambda_k(x) < \infty$, where the intensities cancel all but finitely many factors of the product-form denominator.

## Sources

- David F. Anderson and Tung D. Nguyen, "Results on stochastic reaction networks with non-mass action kinetics", Mathematical Biosciences and Engineering 16 (2019), 2118–2140, <https://doi.org/10.3934/mbe.2019103>; numbering as in arXiv:1712.01716: Theorem 4.1.
