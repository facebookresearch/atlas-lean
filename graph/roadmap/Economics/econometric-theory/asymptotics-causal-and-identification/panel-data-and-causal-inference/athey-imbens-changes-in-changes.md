# Athey-Imbens changes-in-changes identification

Athey and Imbens showed that when untreated outcomes are a strictly monotone function of a scalar unobservable whose distribution within each group is stable over time, the counterfactual untreated outcome distribution of the treated group is identified by a quantile transformation.

**Setting.** Groups $g\in\{0,1\}$ and periods $t\in\{0,1\}$; only group 1 in period 1 is treated. Untreated outcomes are $Y^N=h(U,t)$ with $h(\cdot,t)$ strictly increasing in a scalar $U$, and the law of $U$ given $G=g$ does not depend on $t$. Assume $\operatorname{supp}(U\mid G=1)\subseteq\operatorname{supp}(U\mid G=0)$ and that $Y$ is continuously distributed in each cell. Let $F_{gt}$ be the CDF of observed outcomes in cell $(g,t)$, with $F_{00}^{-1}$ its quantile function.

**Theorem (Athey and Imbens 2006).** The CDF of untreated outcomes for the treated group in period 1 is

$$
F_{Y^N,11}(y)=F_{10}\big(F_{00}^{-1}(F_{01}(y))\big),\qquad y\in\operatorname{supp}(Y_{01}),
$$

and in particular $\mathbb{E}[Y^N_{11}]=\mathbb{E}\big[F_{01}^{-1}(F_{00}(Y_{10}))\big]$. Hence the average and quantile treatment effects on the treated are identified, and the construction is invariant to strictly increasing transformations of the outcome.

**Proof.** The map $k(y)=h(h^{-1}(y,0),1)$ carries period-0 to period-1 untreated outcomes for every unit, so $Y^N_{11}$ has the law of $k(Y_{10})$; from group 0, $k=F_{01}^{-1}\circ F_{00}$, and the support condition makes this valid on group 1.

## Depends on

- [Nonadditive model with a monotone unobservable](../../nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md)

## Proof depends on

None.

## Sources

- [S. Athey and G. W. Imbens, Identification and Inference in Nonlinear Difference-in-Differences Models, Econometrica 74 (2006), 431-497](https://doi.org/10.1111/j.1468-0262.2006.00668.x)
