# PAC bound for linearly combined model ensembles

Use the setting of the page on the [optimistic version-space algorithm](optimistic-version-space-algorithm-for-model-ensembles.md): $K$ base models combined through $d$-dimensional simplex features, horizon $H$, total rewards in $[0,1]$, and approximation error $\theta$ for the true environment $M^\ast$. Let $\varepsilon\in(0,1]$ and $\delta\in(0,1)$, and put

$$
T=1+\Bigl\lfloor\frac{dK\,\log(61\,dKH/\varepsilon)}{\log(5/3)}\Bigr\rfloor,\qquad
n_{\mathrm{eval}}=\Bigl\lceil\frac{32H^2}{\varepsilon^2}\log\frac{4T}{\delta}\Bigr\rceil,\qquad
n=\Bigl\lceil\frac{1800\,d^2KH^2}{\varepsilon^2}\log\frac{8dKT}{\delta}\Bigr\rceil .
$$

**Theorem.** With probability at least $1-\delta$ the algorithm with the sample sizes $n_{\mathrm{eval}}$ and $n$ stops after at most $T$ iterations and returns a policy $\pi$ with

$$
v^\pi\ge v^\ast-\varepsilon-(3\sqrt{dK}+2)H\theta .
$$

Then it has used at most

$$
T\,(n_{\mathrm{eval}}+n)=O\Bigl(\frac{d^3K^2H^2}{\varepsilon^2}\,\log\frac{2dKH}{\varepsilon}\,\log\frac{2dKH}{\varepsilon\delta}\Bigr)
$$

trajectories in $M^\ast$. The bound does not depend on the numbers of states and actions.

The bound counts only trajectories in the true environment. The optimization over the version space in each iteration is taken as given.

## Depends on

- [Optimistic version-space algorithm for linear combinations of base models](optimistic-version-space-algorithm-for-model-ensembles.md)

## Proof depends on

- [The version-space algorithm with accurate estimates stops after few iterations](iterations-of-the-version-space-algorithm-with-accurate-estimates.md)
- [The value gap of an optimistic model as a linear function of the mixing weights](value-gap-of-an-optimistic-model-as-a-linear-function.md), for the ranges of the variables
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

First compare the statement with the cited theorem, in particular its number of iterations. The proof is a union bound over the iterations. For $\hat Z_t$ it uses the $K^d$ matrices in $\mathcal W_0$ with entries $0$ and $1$, whose convex hull is $\mathcal W_0$.

## Remarks

The source's claims beyond the statement above. Theorem 4.1 has the same sample sizes with $T=dK\log(2\sqrt{2K}H/\varepsilon)/\log(5/3)$ as the bound for the number of iterations (not read; unverified).

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Theorem 4.1 and Corollaries 4.2–4.3 (not read; unverified), for the theorem.
- The form given here, with its value of $T$, and its proof are derived here.
