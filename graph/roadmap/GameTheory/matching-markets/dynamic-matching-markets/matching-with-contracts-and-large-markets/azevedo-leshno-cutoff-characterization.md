# Supply and demand for continuum matching

In a college admissions market with a continuum of students, stable matchings are exactly those given by market-clearing score cutoffs; under full support the cutoffs are unique and limit large finite markets.

**Setting.** Finitely many colleges $C$ with capacities $S_c>0$. A student type is $\theta=(\succ^\theta,e^\theta)$ with a strict preference over $C\cup\{\emptyset\}$ and scores $e^\theta\in[0,1]^C$; types are distributed by a Borel probability measure $\eta$ with no mass on any score level $\{e^\theta_c=x\}$. For cutoffs $P\in[0,1]^C$, student $\theta$ demands $D^\theta(P)$, her favorite among $\{c:e^\theta_c\ge P_c\}\cup\{\emptyset\}$, and $D_c(P)=\eta(\{\theta:D^\theta(P)=c\})$. Cutoffs are market clearing if $D_c(P)\le S_c$ for all $c$, with equality whenever $P_c>0$.

**Theorem (Azevedo and Leshno 2016).** (i) A matching is stable if and only if it assigns each type $\theta$ to $D^\theta(P)$ for some market-clearing $P$ (up to null sets). (ii) If $\eta$ has full support, the market-clearing cutoff vector is unique, so the stable matching is unique. (iii) If empirical type distributions and normalized capacities of finite economies converge to those of the continuum economy and it has a unique stable matching, any sequence of finite stable matchings converges to that stable matching in the source's matching topology. Convergence to a single cutoff vector instead requires a unique market-clearing cutoff vector, as under full support.

## Expansion

- Show that any stable matching induces cutoffs (the essential infimum of the admitted scores at full colleges, $0$ elsewhere) that clear the market, and conversely.
- Under full support, prove that the excess demand map is strictly monotone in a suitable sense, giving a unique clearing vector.
- Use continuity of demand in the type distribution to pass from finite to continuum economies.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Azevedo and Leshno, A Supply and Demand Framework for Two-Sided Matching Markets, Journal of Political Economy 124 (2016), 1235-1268](https://doi.org/10.1086/687476)
