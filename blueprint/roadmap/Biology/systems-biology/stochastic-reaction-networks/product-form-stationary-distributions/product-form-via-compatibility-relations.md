# Product form via compatibility relations

This page asks when a stochastic reaction network has product-form stationary distributions, in the case where its irreducible components are the integer points of dilated simplices. The answer is given by relations between the stationary distributions on adjacent components.

**Setting.** Let $(\mathcal{G}, \kappa)$ be a stochastic reaction network on species $S_1, \dots, S_n$ with rate vector $\kappa$. Its state space decomposes into irreducible, positive recurrent components that are the integer points of dilated simplices,

$$\Gamma_l = \Big\{x \in \mathbb{Z}_{\ge 0}^n : \sum_i x_i = l\Big\}, \qquad l \in \mathcal{I} = \mathbb{Z}_{\ge 1},$$

with stationary distributions $\pi_l$ positive on $\Gamma_l$. We write $\pi_i$ for the distribution on $\Gamma_i$. Here $e_j$ is the $j$-th unit vector of $\mathbb{Z}^n$, and $x_j$ is the $j$-th coordinate of $x$. The network has *product form* if there are $f_i : \mathbb{N} \to \mathbb{R}_{>0}$ with $\pi_l(x) = Z_l^{-1}\prod_i f_i(x_i)$ on every $\Gamma_l$. The normalizing constant is $Z_l = \sum_{x \in \Gamma_l} \prod_i f_i(x_i)$.

**Theorem.** $(\mathcal{G}, \kappa)$ has product form if and only if:

(a) for all $x, x + e_j - e_k \in \Gamma_i$ and $y, y + e_j - e_k \in \Gamma_{i+1}$ with $x_j = y_j$, $x_k = y_k$,

$$\pi_i(x + e_j - e_k)\,\pi_{i+1}(y) = \pi_{i+1}(y + e_j - e_k)\,\pi_i(x);$$

(b) for all $x, z \in \Gamma_i$; $x + e_j, y, z + e_k, w \in \Gamma_{i+1}$; $y + e_j, w + e_k \in \Gamma_{i+2}$ with $x_j = y_j$ and $z_k = w_k$,

$$\pi_{i+1}(x+e_j)\,\pi_{i+1}(y)\,\pi_{i+2}(w+e_k)\,\pi_i(z) = \pi_{i+1}(z+e_k)\,\pi_{i+1}(w)\,\pi_{i+2}(y+e_j)\,\pi_i(x).$$

If $\mathcal{I} = \mathbb{Z}_{\ge m}$ with $m \ge 2$, product form still implies (a) and (b).

## Proof sketch

Product form makes ratios $\pi_l(x + e_j - e_k)/\pi_l(x) = \frac{f_j(x_j+1) f_k(x_k-1)}{f_j(x_j) f_k(x_k)}$ depend only on the coordinates $x_j, x_k$, which is what (a) and (b) express across adjacent simplices; conversely these relations let one define the $f_i$ consistently by walking through $\Gamma_l$ and $\Gamma_{l+1}$.

## Sources

- Beatriz Pascual-Escudero and Linard Hoessly, "An Algebraic Approach to Product-form Stationary Distributions for Some Reaction Networks", *SIAM Journal on Applied Dynamical Systems* 21 (2022), 588–615, <https://doi.org/10.1137/21m1401498>. Preprint version: arXiv:2012.03227 (2020), Theorem 3.5, <https://doi.org/10.48550/arXiv.2012.03227>.
