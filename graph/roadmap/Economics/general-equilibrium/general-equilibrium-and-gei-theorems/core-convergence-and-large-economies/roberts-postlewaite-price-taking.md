# Roberts-Postlewaite incentives for price-taking

Roberts and Postlewaite showed that in large replica exchange economies an individual gains almost nothing by misreporting preferences to the Walrasian mechanism, provided the equilibrium price correspondence is continuous at the limit.

**Setting.** Let $\mathcal{E}_r$ be the $r$-fold replica of a base exchange economy whose type $t$ has a continuous, strictly convex, strongly monotone preference with continuous utility representation $u_t$ and endowment $\omega_t\in\mathbb{R}^{\ell}_{++}$. Let $\mathcal{P}$ be a class of admissible reported preferences containing the true ones and satisfying the same assumptions. For a reported profile, the Walrasian mechanism selects an equilibrium of the reported economy, and $x_{t1}(\succsim',r)$ denotes the bundle of consumer $(t,1)$ when it reports $\succsim'$ and all others report truthfully.

**Theorem (Roberts and Postlewaite 1976).** Suppose the Walrasian equilibrium price correspondence is single-valued and continuous at the base economy, in the space of economies given by type distributions. Then for every type $t$

$$
\lim_{r\to\infty}\ \sup_{\succsim'\in\mathcal{P}}\Big[u_t\big(x_{t1}(\succsim',r)\big)-u_t\big(x_{t1}(\succsim_t,r)\big)\Big]=0 .
$$

At economies where the price correspondence is discontinuous, a single agent's report can move prices discretely and the gain from manipulation need not vanish.

## Depends on

[Replica exchange economy](replica-exchange-economy.md)

## Proof depends on

None.

## Expansion

- A single misreport changes the type distribution of $\mathcal{E}_r$ by mass $1/(mr)$, which tends to zero.
- Continuity of the price correspondence at the base economy implies the induced equilibrium prices converge to the truthful price uniformly over reports in $\mathcal{P}$.
- The misreporter's bundle is affordable at those prices, so its utility is at most the indirect utility at nearly the truthful price, which is approached by the truthful bundle.

## Sources

- [Roberts and Postlewaite (1976), The Incentives for Price-Taking Behavior in Large Exchange Economies, Econometrica 44, 115-127](https://doi.org/10.2307/1911385)
