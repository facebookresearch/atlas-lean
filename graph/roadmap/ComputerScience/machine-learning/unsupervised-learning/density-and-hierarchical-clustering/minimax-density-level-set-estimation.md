# Tsybakov's minimax rates for density level set estimation

For densities crossing the level at polynomial rate near a star-shaped Lipschitz level set in dimension $d\ge2$, no estimator beats the Hausdorff rate $(n/\log n)^{-1/(d+2\alpha)}$, and histogram plug-in estimators attain it up to an arbitrarily slowly growing factor over related classes.

**Theorem (Tsybakov; Singh–Scott–Nowak).** Let $X_1,\dots,X_n$ be i.i.d. with density $f$ on $\mathcal X=[0,1]^d$, $d\ge1$, fix a level $\lambda$ with $0<\lambda<f_{\max}$, let $G=\{x:f(x)\ge\lambda\}$, let $\rho(x,\partial G)$ be the distance to its boundary and $d_\infty$ the Hausdorff distance, set to $\sqrt d$ when exactly one of the two sets is empty. Fix $0<\alpha<\infty$.

1. (lower bound; Tsybakov, Theorem 4) Let $d\ge2$. For the class $\mathcal F_{SL}(\alpha)$ of densities, as defined in the source, whose level set is star-shaped with a Lipschitz boundary function and which are $\alpha$-regular at the level, there is $c>0$ such that for large $n$,

$$
\inf_{\hat G_n}\sup_{f\in\mathcal F_{SL}(\alpha)}\mathbb E\,d_\infty(\hat G_n,G)\ge c\Big(\frac{n}{\log n}\Big)^{-1/(d+2\alpha)}.
$$

2. (matching upper bound; Singh–Scott–Nowak) Fix $C_1,\delta_1,\varepsilon_0,C_3>0$, the same for all densities, and let $\mathcal F_1^*(\alpha)$ be the class of densities bounded by $f_{\max}$ satisfying (A1) $|f(x)-\lambda|\ge C_1\rho(x,\partial G)^\alpha$ whenever $|f(x)-\lambda|\le\delta_1$, and (B) for all $\varepsilon\le\varepsilon_0$ the inner $\varepsilon$-cover $I_\varepsilon(G)$ (the union of closed $\varepsilon$-balls contained in $G$) is nonempty and every $x\in\partial G$ satisfies $\rho(x,I_\varepsilon(G))\le C_3\varepsilon$. For $d\ge2$ and suitable values of these constants the densities in Tsybakov's lower-bound construction lie in $\mathcal F_1^*(\alpha)$, so the lower bound in part 1 holds over $\mathcal F_1^*(\alpha)$. Conversely, with $\alpha$ known, the histogram plug-in estimator at dyadic resolution $2^{-j}\asymp s_n(n/\log n)^{-1/(d+2\alpha)}$, for any monotone diverging $s_n$ with $s_n(n/\log n)^{-1/(d+2\alpha)}\to0$, satisfies

$$
\sup_{f\in\mathcal F_1^*(\alpha)}\mathbb E\,d_\infty(\hat G_j,G)\le C\,s_n\Big(\frac{n}{\log n}\Big)^{-1/(d+2\alpha)}
$$

with $C$ depending on $C_1,C_3,\varepsilon_0,f_{\max},\delta_1,d,\alpha$. Hence for $d\ge2$, and for such constants, $(n/\log n)^{-1/(d+2\alpha)}$ is the minimax Hausdorff rate over $\mathcal F_1^*(\alpha)$, up to the factor $s_n$. For $d=1$ only the upper bound is claimed: a star-shaped set is then an interval, its boundary has two points, and there is no growing family of bumps from which the logarithm in part 1 could come.

## Expansion

Lower bound: Fano's lemma over a finite family of densities in the class whose level sets differ by local radial bumps of the boundary, each bump having height of order $(n/\log n)^{-1/(d+2\alpha)}$; the logarithm comes from the number of hypotheses. Upper bound: by (A1), any point wrongly included or excluded by the histogram plug-in has density within the histogram error of $\lambda$, hence lies within distance of order that error to the power $1/\alpha$ of the boundary; with high probability only cells near the boundary err, and (B) prevents narrow features, so the Hausdorff error scales with the cell side length chosen to balance bias and variance.

## Depends on

- [Kernel density estimator](../../../../Probability/nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)

## Proof depends on

- [Kernel density estimator](../../../../Probability/nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)

## Sources

- A. B. Tsybakov, *On nonparametric estimation of density level sets*, Annals of Statistics 25(3) (1997), Hausdorff-distance minimax lower bound for star-shaped classes (Theorem 4). <https://doi.org/10.1214/aos/1069362732>
- A. Singh, C. Scott and R. Nowak, *Adaptive Hausdorff estimation of density level sets*, Annals of Statistics 37(5B) (2009), assumptions [A1] and [B], Lemma 1, Proposition 1 and Theorem 1. <https://doi.org/10.1214/08-AOS661>
