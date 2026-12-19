# Renewable stock with harvest dynamics

A renewable resource stock grows by a concave natural growth law and is reduced by harvest; harvesting earns price minus a stock-dependent unit cost, the standard frame for fishery and bioeconomic optimization.

**Setting.** The stock $x_t\in[0,K]$ with carrying capacity $K>0$ obeys

$$
\dot x_t=F(x_t)-h_t,
$$

where $F\in C^{2}([0,K])$ satisfies $F(0)=F(K)=0$, $F(x)>0$ on $(0,K)$ and $F''<0$. Harvest is a measurable control with $0\le h_t\le h_{\max}$ and $h_{\max}>\max_{[0,K]}F$.

**Definition (Harvest economy).** The output price $p>0$ is constant and the unit harvest cost $c(x)$ is $C^{1}$ with $c'(x)\le0$, so the net revenue flow is $(p-c(x_t))h_t$. The maximum sustainable yield stock $x_{\mathrm{MSY}}\in(0,K)$ is the unique point with $F'(x_{\mathrm{MSY}})=0$. A standard example is logistic growth $F(x)=gx(1-x/K)$ with $g>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Clark (1990), Mathematical Bioeconomics: The Optimal Management of Renewable Resources, 2nd ed., Wiley.
- [Review record of Clark, Mathematical Bioeconomics, Biometrics 49 (1993), 674](https://doi.org/10.2307/2532591)
- [Clark and Munro (1975), The economics of fishing and modern capital theory: A simplified approach, Journal of Environmental Economics and Management 2, 92-106](https://doi.org/10.1016/0095-0696(75)90002-9)
