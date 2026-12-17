# Rationalizability can be tested on a finite grid

*Setting.* Let $s \ge 1$ be the number of states, indexed $0, \dots, s-1$; for $\mathbf x, \mathbf y \in \mathbb R^{s}$ write $\mathbf x > \mathbf y$ if $\mathbf x \ge \mathbf y$ coordinatewise and $\mathbf x \ne \mathbf y$. A *dataset* is a finite family $\mathcal O = \{(\mathbf x^t, B^t)\}_{t=0}^{T-1}$ of compact sets $B^t \subseteq \mathbb R^{s}_+$ and chosen bundles $\mathbf x^t \in B^t$. The *upper boundary* $\partial B^t$ is the set of $\mathbf x \in B^t$ with no $\mathbf x' \in B^t$ such that $\mathbf x' > \mathbf x$, and the *downward extension* is

$$\underline B^t = \{\mathbf y \in \mathbb R^{s}_+ : \mathbf y \le \mathbf x \text{ for some } \mathbf x \in B^t\}.$$

Let $\phi(\cdot, t) : \mathbb R^{s}_+ \to \mathbb R$, $t = 0, \dots, T-1$, be continuous and strictly increasing ($\phi(\mathbf z, t) > \phi(\mathbf z', t)$ whenever $\mathbf z > \mathbf z'$). The dataset is *rationalizable* by $\{\phi(\cdot, t)\}$ if there is a continuous strictly increasing *Bernoulli function* $u : \mathbb R_+ \to \mathbb R_+$ with $\phi(\mathbf u(\mathbf x^t), t) \ge \phi(\mathbf u(\mathbf y), t)$ for all $\mathbf y \in B^t$ and all $t$, where $\mathbf u(\mathbf x) = (u(x_0), \dots, u(x_{s-1}))$. Let

$$R^* = \{0\} \cup \{x^t_i : t = 0, \dots, T-1,\ i = 0, \dots, s-1\},$$

let $R$ be a finite subset of $\mathbb R_+$ containing $R^*$, and let $\mathcal L = R^{s}$. For $\bar u : R \to \mathbb R_+$ consider the conditions

$$\phi(\bar{\mathbf u}(\mathbf x^t), t) \ge \phi(\bar{\mathbf u}(\mathbf y), t) \text{ for all } \mathbf y \in \underline B^t \cap \mathcal L, \qquad \phi(\bar{\mathbf u}(\mathbf x^t), t) > \phi(\bar{\mathbf u}(\mathbf y), t) \text{ for all } \mathbf y \in (\underline B^t \setminus \partial B^t) \cap \mathcal L,$$

for every $t$.

**Theorem.** If $\mathcal O$ is rationalizable by $\{\phi(\cdot, t)\}$ with Bernoulli function $u$, then the restriction of $u$ to $R$ satisfies both conditions. Conversely, if some strictly increasing $\bar u : R \to \mathbb R_+$ satisfies both conditions, then there is a Bernoulli function $u : \mathbb R_+ \to \mathbb R_+$ extending $\bar u$ with which $\mathcal O$ is rationalizable by $\{\phi(\cdot, t)\}$.

## Sources

- M. Polisson, J. K.-H. Quah and L. Renou, "Revealed preferences over risk and uncertainty", *American Economic Review* 110(6) (2020), 1782–1820, <https://doi.org/10.1257/aer.20180210>, Section I (datasets with compact constraint sets, upper boundary and downward extension, footnotes 14 and 16, rationalizability (2), consequence (4)) and Section I.A (the sets (5), the grid, conditions (6) and (7), Theorem 1). The source writes the downward extension with an overbar.
