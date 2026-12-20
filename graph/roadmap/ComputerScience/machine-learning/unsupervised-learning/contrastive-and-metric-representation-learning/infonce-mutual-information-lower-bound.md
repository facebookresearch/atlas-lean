# InfoNCE is a lower bound on mutual information bounded by log K

For any critic, the InfoNCE objective with $K$ samples is a lower bound on mutual information that can never exceed $\log K$, and it approaches the information with the log density-ratio critic as $K$ grows.

**Theorem (InfoNCE bound).** Let $(X,Y)$ have joint law $P_{XY}$ with marginals $P_X,P_Y$, $P_{XY}\ll P_X\otimes P_Y$, and mutual information $I(X;Y)$; let $(X_1,Y_1),\dots,(X_K,Y_K)$ be i.i.d. copies, and let $f:\mathcal X\times\mathcal Y\to\mathbb R$ be any measurable critic for which the expectations below are finite. Define

$$
I_{\mathrm{NCE}}(f)=\mathbb E\Big[\frac1K\sum_{i=1}^K\log\frac{e^{f(X_i,Y_i)}}{\frac1K\sum_{j=1}^Ke^{f(X_i,Y_j)}}\Big].
$$

Then

$$
I_{\mathrm{NCE}}(f)\le I(X;Y)\qquad\text{and}\qquad I_{\mathrm{NCE}}(f)\le\log K.
$$

If the density ratio $\frac{dP_{XY}}{d(P_X\otimes P_Y)}$ takes values in $(0,\infty)$ $(P_X\otimes P_Y)$-almost everywhere (for instance, when the joint and product laws are mutually absolutely continuous), then among real-valued critics $I_{\mathrm{NCE}}$ is maximized by $f^*(x,y)=\log\frac{dP_{XY}}{d(P_X\otimes P_Y)}(x,y)+c(x)$ for any measurable $c$ (equal to $\log\frac{p(y\mid x)}{p(y)}+c(x)$ with densities), and, if $\log\frac{dP_{XY}}{d(P_X\otimes P_Y)}$ is integrable, $I_{\mathrm{NCE}}(f^*)\to I(X;Y)$ as $K\to\infty$. If $K=1$ the objective is identically $0$ for every critic, so every critic attains the supremum. For $K\ge2$, if the ratio vanishes on a set of positive product measure (for example $X=Y$ a fair bit), the supremum over real-valued critics is approached by truncations of $f^*$ but not attained; it is attained only by the extended-valued critic allowing $-\infty$. Because of the $\log K$ ceiling, the bound is necessarily loose when $I(X;Y)>\log K$.

## Expansion

For the ceiling, each summand is the log of $K$ times a softmax probability, at most $\log K$. For the information bound, introduce a uniformly random index $J\in\{1,\dots,K\}$ and data where $Y_J$ is paired with $X$ while the other $Y_j$ are independent draws from $P_Y$; the posterior of $J$ given $(X,Y_1,\dots,Y_K)$ is proportional to the density ratio $\frac{dP_{XY}}{d(P_X\otimes P_Y)}(X,Y_j)$. Then $I_{\mathrm{NCE}}(f)=\log K-\mathbb E[-\log q_f(J\mid X,Y_{1:K})]\le\log K-H(J\mid X,Y_{1:K})=I(J;X,Y_{1:K})\le I(X;Y)$, with equality in the first inequality for the softmax of the log density ratio. Convergence as $K\to\infty$ follows from the law of large numbers in the normalizer.

## Depends on

- [KL-center bound on mutual information](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-center-bound-on-mutual-information.md)

## Proof depends on

- [KL-center bound on mutual information](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-center-bound-on-mutual-information.md)

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. Alemi and G. Tucker, *On variational bounds of mutual information*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97 (2019), Section 2.3 (the multi-sample InfoNCE bound). [https://proceedings.mlr.press/v97/poole19a.html](https://proceedings.mlr.press/v97/poole19a.html)
