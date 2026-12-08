# Polynomial diffusion

A *polynomial* on $\mathbb{R}^d$ is a map $x \mapsto \sum_\alpha c_\alpha x_1^{\alpha_1}\cdots x_d^{\alpha_d}$ with finitely many nonzero coefficients; its degree is the
largest $\alpha_1 + \dots + \alpha_d$ with $c_\alpha \ne 0$. For $E \subseteq \mathbb{R}^d$, a polynomial on $E$ is the restriction to $E$ of a polynomial on
$\mathbb{R}^d$, of degree the least degree of such a polynomial; $\mathrm{Pol}(E)$ is the ring of polynomials on $E$ and $\mathrm{Pol}_n(E)$ the space of
those of degree at most $n$. Let $\mathbb S^d$ be the real symmetric $d \times d$ matrices.

Fix $a : \mathbb{R}^d \to \mathbb S^d$ and $b : \mathbb{R}^d \to \mathbb{R}^d$ with $a_{ij} \in \mathrm{Pol}_2(\mathbb{R}^d)$ and $b_i \in \mathrm{Pol}_1(\mathbb{R}^d)$ for all $i, j$, a
state space $E \subseteq \mathbb{R}^d$, and the operator $\mathcal Gf = \frac12\mathrm{Tr}(a\nabla^2f) + b^{\top}\nabla f$. $\mathcal G$ is *well defined on
$\mathrm{Pol}(E)$* if $\mathcal Gf = 0$ on $E$ for every polynomial $f$ on $\mathbb{R}^d$ with $f = 0$ on $E$ (this holds when $E$ has nonempty interior), and
it is *polynomial on $E$* if it is well defined on $\mathrm{Pol}(E)$, and hence maps $\mathrm{Pol}_n(E)$ to itself for each $n$. A
*polynomial diffusion on $E$* is then any $E$-valued solution of

$$
dX_t = b(X_t)\,dt + \sigma(X_t)\,dW_t
$$

for some $d$-dimensional Brownian motion $W$ and some continuous $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times d}$ with $\sigma\sigma^{\top} = a$ on $E$: a continuous adapted
$E$-valued process $X$ on a filtered probability space carrying $W$, with $X_t = X_0 + \int_0^t b(X_s)\,ds + \int_0^t\sigma(X_s)\,dW_s$ almost surely for
every $t$, where the stochastic integral is the vector whose $i$-th coordinate is $\sum_{j=1}^{d}\int_0^t\sigma_{ij}(X_s)\,dW^j_s$, each term an integral
against the continuous local martingale $W^j$.

## Depends on

- [Multidimensional Brownian motion](../../../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Stochastic integral against a continuous local martingale](../../../it-integral/stochastic-integral-against-continuous-local-mar.md)

## Proof depends on

None. The two assertions are elementary: a polynomial vanishing on a set with nonempty interior is zero, and since the entries of $a$ and $b$ have degree at most $2$ and $1$, $\mathcal G$ does not raise the degree.

## Sources

- D. Filipović and M. Larsson, "Polynomial diffusions and applications in finance", *Finance and Stochastics* 20(4):931–972, 2016, <https://doi.org/10.1007/s00780-016-0304-4>, Section 1 (notation for polynomials on $E$), Section 2 ((2.1)–(2.3)) and Definition 2.1 with the sentences before it. Accepted manuscript; not compared with the typeset version.
