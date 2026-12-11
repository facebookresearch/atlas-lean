# Rationalizability can be tested on a finite grid

*Setting.* Let $\bar s \ge 1$ be the number of states; for $\mathbf x, \mathbf y \in \mathbb R^{\bar s}$ write $\mathbf x > \mathbf y$ if $\mathbf x \ge \mathbf y$ coordinatewise and $\mathbf x \ne \mathbf y$. A *dataset* is a finite family $\mathcal O = \{(\mathbf x^t, B^t)\}_{t=1}^T$ of compact sets $B^t \subseteq \mathbb R^{\bar s}_+$ and chosen bundles $\mathbf x^t \in B^t$. The *upper boundary* $\partial B^t$ is the set of $\mathbf x \in B^t$ with no $\mathbf x' \in B^t$ such that $\mathbf x' > \mathbf x$, and the *downward extension* is

$$\underline B^t = \{\mathbf y \in \mathbb R^{\bar s}_+ : \mathbf y \le \mathbf x \text{ for some } \mathbf x \in B^t\}.$$

Let $\phi(\cdot, t) : \mathbb R^{\bar s}_+ \to \mathbb R$, $t = 1, \dots, T$, be continuous and strictly increasing ($\phi(\mathbf z, t) > \phi(\mathbf z', t)$ whenever $\mathbf z > \mathbf z'$). The dataset is *rationalizable* by $\{\phi(\cdot, t)\}$ if there is a continuous strictly increasing *Bernoulli function* $u : \mathbb R_+ \to \mathbb R_+$ with $\phi(\mathbf u(\mathbf x^t), t) \ge \phi(\mathbf u(\mathbf x), t)$ for all $\mathbf x \in B^t$ and all $t$, where $\mathbf u(\mathbf x) = (u(x_1), \dots, u(x_{\bar s}))$. Let

$$\mathcal R^* = \{0\} \cup \{x^t_s : t = 1, \dots, T,\ s = 1, \dots, \bar s\},$$

let $\mathcal R$ be a finite subset of $\mathbb R_+$ containing $\mathcal R^*$, and let $\mathcal L = \mathcal R^{\bar s}$. For $\bar u : \mathcal R \to \mathbb R_+$ consider the conditions

$$\phi(\bar{\mathbf u}(\mathbf x^t), t) \ge \phi(\bar{\mathbf u}(\mathbf x), t) \text{ for all } \mathbf x \in \underline B^t \cap \mathcal L, \qquad \phi(\bar{\mathbf u}(\mathbf x^t), t) > \phi(\bar{\mathbf u}(\mathbf x), t) \text{ for all } \mathbf x \in (\underline B^t \setminus \partial B^t) \cap \mathcal L,$$

for every $t$.

**Theorem.** If $\mathcal O$ is rationalizable by $\{\phi(\cdot, t)\}$ with Bernoulli function $u$, then the restriction of $u$ to $\mathcal R$ satisfies both conditions. Conversely, if some strictly increasing $\bar u : \mathcal R \to \mathbb R_+$ satisfies both conditions, then there is a Bernoulli function $u : \mathbb R_+ \to \mathbb R_+$ extending $\bar u$ with which $\mathcal O$ is rationalizable by $\{\phi(\cdot, t)\}$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

The source's proof of Theorem 1 (appendix, Lemma 1) is an induction on dimension. It uses sequential compactness of compact sets in $\mathbb R^m$, the continuity of $\phi$, and a continuous strictly increasing interpolation of $\bar u$, and it obtains the necessity direction from consequence (4) in Section I.

## Sources

- M. Polisson, J. K.-H. Quah and L. Renou, "Revealed preferences over risk and uncertainty", *American Economic Review* 110(6) (2020), 1782–1820, <https://doi.org/10.1257/aer.20180210>, Section I (datasets with compact constraint sets, upper boundary and downward extension, footnotes 14 and 16, rationalizability (2), consequence (4)) and Section I.A (the sets (5), the grid, conditions (6) and (7), Theorem 1). The source writes the downward extension with an overbar.
