# Heckscher–Ohlin trade theorem

A country exports the good that uses its abundant factor intensively. Precisely, work in the [Heckscher–Ohlin two-by-two model](heckscher-ohlin-two-by-two-model.md) with good 1 capital intensive and no factor-intensity reversals, strictly positive goods and factor prices, and the model's identical homothetic preferences with common continuous, strictly decreasing relative demand $R_D$. Suppose both countries are incompletely specialized in autarky and in a free-trade equilibrium, so each autarky relative price $p^c_{\mathrm{aut}}$ lies in country $c$'s diversification cone and the free-trade relative price $p^w$ lies in both cones. Suppose $H$ is capital abundant in the physical sense:

$$\frac{K^H}{L^H}\gt \frac{K^F}{L^F}.$$

Then:

1. autarky relative prices satisfy $p^H_{\mathrm{aut}}\lt p^w\lt p^F_{\mathrm{aut}}$, where $p=p_1/p_2$, and $H$ is also capital abundant in the price sense;
2. in that free-trade equilibrium, $H$ exports the capital-intensive good and imports the labor-intensive good:

    $$y^H_1-D^H_1\gt 0\quad\text{and}\quad y^H_2-D^H_2\lt 0.$$

## Depends on

- [Heckscher–Ohlin two-by-two model](heckscher-ohlin-two-by-two-model.md)

## Proof depends on

- [Shephard's lemma for unit cost functions](../stolper-samuelson-theorem/has-fderiv-at.md)

## Expansion

1. **Goods prices determine factor prices.** For an incompletely specialized country, zero profits give $p=c_1(w,r)/c_2(w,r)=c_1(\omega,1)/c_2(\omega,1)$ with $\omega=w/r\gt 0$, by homogeneity of degree one. The unit cost functions are continuously differentiable (model page), so Shephard's lemma applies and gives $\frac{d}{d\omega}\ln c_i(\omega,1)=a_{Li}/c_i=1/(\omega+k_i)$ with $k_i=a_{Ki}/a_{Li}\gt 0$; here $c_i(\omega,1)=a_{Li}(\omega+k_i)$ with $a_{Li}\gt 0$, so no denominator vanishes. Hence

    $$\frac{d}{d\omega}\ln\frac{c_1(\omega,1)}{c_2(\omega,1)}=\frac{1}{\omega+k_1}-\frac{1}{\omega+k_2}\lt 0,$$

    since $k_1\gt k_2$. So on the diversification cones, $r/w$ is the same strictly increasing function of $p$ in both countries.
2. **Relative supply at a common diversified price.** At a fixed $p$ the input ratios $k_i=k_i(\omega(p))$ are fixed, with $k_1\gt k_2$. Writing $L_i=a_{Li}y_i$ for the labor in sector $i$, full employment reads $L_1+L_2=L$ and $k_1L_1+k_2L_2=K$, so with $k=K/L$,

    $$\frac{y_1}{y_2}=\frac{a_{L2}}{a_{L1}}\cdot\frac{k-k_2}{k_1-k},$$

    and both outputs are positive exactly when $k_2\lt k\lt k_1$, which describes the diversification cone. The right side is strictly increasing in $k$, with derivative proportional to $(k_1-k_2)/(k_1-k)^2\gt 0$ (the Rybczynski effect). So at every $p$ in both countries' cones, in particular at $p^w$, the relative supply of good 1 is strictly larger in $H$ than in $F$. Outside the cones this comparison can fail; for instance, both ratios are $0$ when both countries specialize in good 2.
3. **Own-country supply monotonicity.** Competitive outputs maximize national revenue $p_1y_1+p_2y_2$ over the country's feasible outputs: for feasible $y'$, zero profits and the definition of unit cost give $p_1y'_1+p_2y'_2\le c_1(w,r)y'_1+c_2(w,r)y'_2\le wL+rK=p_1y_1+p_2y_2$. Comparing the revenue inequalities at two relative prices $p\lt p'$ with outputs $y$ and $y'$ gives $(p'-p)(y'_1-y_1)\ge 0$ and then $y'_2\le y_2$. So a country's relative supply $y_1/y_2$ is nondecreasing in $p$ wherever it produces good 2.
4. **Autarky prices bracket the trade price.** Both countries' demands have ratio $R_D(p^w)$ at $p^w$, so world relative demand is $R_D(p^w)$, and world market clearing makes it equal world relative supply $(y^H_1+y^F_1)/(y^H_2+y^F_2)$. By step 2 this lies strictly between the two countries' relative supplies:

    $$\frac{y^F_1}{y^F_2}\lt R_D(p^w)\lt\frac{y^H_1}{y^H_2}\qquad\text{at }p^w.$$

    If $p^H_{\mathrm{aut}}\ge p^w$, then by step 3 the relative supply of $H$ at $p^H_{\mathrm{aut}}$ would be at least its value at $p^w$, hence strictly above $R_D(p^w)\ge R_D(p^H_{\mathrm{aut}})$, contradicting autarky market clearing at $p^H_{\mathrm{aut}}$. So $p^H_{\mathrm{aut}}\lt p^w$, and symmetrically $p^F_{\mathrm{aut}}\gt p^w$. Step 1 then gives $(r/w)^H_{\mathrm{aut}}\lt (r/w)^F_{\mathrm{aut}}$.
5. **Trade pattern.** At $p^w$, step 4 gives $y^H_1/y^H_2\gt R_D(p^w)=D^H_1/D^H_2$. The budget holds with equality, so trade is balanced, $p_1(y^H_1-D^H_1)+p_2(y^H_2-D^H_2)=0$. If $y^H_1\le D^H_1$, balance would force $y^H_2\ge D^H_2$ and $y^H_1/y^H_2\le D^H_1/D^H_2$, a contradiction. So $y^H_1\gt D^H_1$ and $y^H_2\lt D^H_2$.
6. Jones (1956) compares the physical and price definitions of factor abundance; under the identical homothetic preferences assumed here they agree, which is the content of item 1.

## Sources

- Ronald W. Jones, *Factor Proportions and the Heckscher-Ohlin Theorem*, *The Review of Economic Studies* 24(1):1–10, 1956, [doi:10.2307/2296232](https://doi.org/10.2307/2296232), for the theorem and the comparison of the physical and price definitions of factor abundance; no section or page locator is given because the article was not read, and the proof above does not rely on it (not read; unverified).
- Paul A. Samuelson, *International Trade and the Equalisation of Factor Prices*, *The Economic Journal* 58(230):163–184, 1948, [doi:10.2307/2225933](https://doi.org/10.2307/2225933), Section VIII (pp. 172–174), for the dependence of factor proportions on the factor-price ratio and the bounds on factor-price ratios within which both goods are produced, used in steps 1 and 2.
