# Contrastive unsupervised representation learning bound

Under a latent-class model of positive and negative pairs, the downstream mean-classifier loss of any representation is bounded by an affine function of its contrastive loss, after subtracting the collision term $\tau\ell(0)$.

**Theorem (Saunshi–Plevrakis–Arora–Khodak–Khandeparkar).** Let $\mathcal C$ be a set of latent classes with distribution $\rho$, and for $c\in\mathcal C$ let $\mathcal D_c$ be a distribution on inputs $\mathcal X$. A positive pair $(x,x^+)$ is drawn as $c\sim\rho$, $x,x^+\sim\mathcal D_c$ independently, and a negative $x^-\sim\mathcal D_{c^-}$ with independent $c^-\sim\rho$. Let $f:\mathcal X\to\mathbb R^d$ be a representation with $\|f(x)\|\le R$, let $\ell$ be a convex nonincreasing loss on $\mathbb R$ (logistic or hinge), and let

$$
L_{\mathrm{un}}(f)=\mathbb E\,\ell\big(f(x)^\top(f(x^+)-f(x^-))\big).
$$

For binary tasks $\{c_1,c_2\}$ drawn from $\rho^2$ conditioned on $c_1\ne c_2$, let $L_{\mathrm{sup}}^\mu(f)$ be the average supervised loss of the mean classifier with weights $\mu_c=\mathbb E_{x\sim\mathcal D_c}f(x)$, and let $\tau=\mathbb P_{c,c'\sim\rho}(c=c')<1$. Then for every such $f$,

$$
L_{\mathrm{sup}}^\mu(f)\le\frac{1}{1-\tau}\big(L_{\mathrm{un}}(f)-\tau\,\ell(0)\big).
$$

With the normalization $\ell(0)=1$ used in the source (hinge loss, or logistic loss in base $2$), the right side is $\frac{1}{1-\tau}(L_{\mathrm{un}}(f)-\tau)$. For the empirical contrastive minimizer $\hat f$ over a class $\mathcal F$ of such bounded representations, $L_{\mathrm{sup}}^\mu(\hat f)\le\frac{1}{1-\tau}\big(L_{\mathrm{un}}(f)-\tau\ell(0)\big)+\frac{\mathrm{Gen}_n}{1-\tau}$ for all $f\in\mathcal F$ with probability at least $1-\delta$, where $\mathrm{Gen}_n$ is the source's generalization term of order the Rademacher complexity of $\mathcal F$ plus $\sqrt{\log(1/\delta)/n}$ terms.

## Expansion

Condition on the classes of the positive and negative samples. When $c^-\ne c$, apply Jensen's inequality (convexity of $\ell$) to average $f(x^+)$ and $f(x^-)$ into class means, which yields the supervised mean-classifier loss on the pair $\{c,c^-\}$. When $c^-=c$, which has probability $\tau$, Jensen gives the lower bound $\ell(0)$, not $1$, unless $\ell$ is normalized. Rearrange. For the empirical clause, use boundedness of $f$ and Lipschitzness of $\ell$ on the bounded range for a vector-valued Rademacher contraction bound.

## Depends on

- [Fixed-margin Rademacher generalization bound](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/fixed-margin-rademacher-bound.md)

## Proof depends on

- [Fixed-margin Rademacher generalization bound](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/fixed-margin-rademacher-bound.md)

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, *A theoretical analysis of contrastive unsupervised representation learning*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97 (2019), Lemma 4.3 and Theorem 4.1. [https://proceedings.mlr.press/v97/saunshi19a.html](https://proceedings.mlr.press/v97/saunshi19a.html)
