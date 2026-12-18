# Heckscher–Ohlin two-by-two model

The Heckscher–Ohlin model has two countries $H$ and $F$, two goods $i\in\{1,2\}$, and two factors, labor $L$ and capital $K$. Country $c\in\{H,F\}$ has endowment $(K^c,L^c)$ with $K^c,L^c\gt 0$. Factors move freely between the two sectors of a country and do not move between countries. All goods prices $p_1,p_2$ and factor prices $w,r$ (the wage and the rental rate) are strictly positive.

- **Technology.** Both countries share production functions $y_i=f_i(K_i,L_i)$ that are continuous on $[0,\infty)^2$, increasing, and homogeneous of degree one, with both inputs essential: $f_i(K,0)=f_i(0,L)=0$ and $f_i(K,L)\gt 0$ for $K,L\gt 0$. Each $f_i$ is strictly quasi-concave on the open quadrant $(0,\infty)^2$: $f_i\big((x+x')/2\big)\gt\min\{f_i(x),f_i(x')\}$ for distinct $x,x'\in(0,\infty)^2$. Strict quasi-concavity is not required on the axes, where essentiality makes $f_i$ vanish. The unit cost function is

    $$c_i(w,r)=\min\{wL_i+rK_i : f_i(K_i,L_i)\ge 1\}.$$

    For $w,r\gt 0$ the minimum is attained. Every minimizer has both inputs positive, because $f_i$ vanishes on the axes, so strict quasi-concavity on the open quadrant makes the minimizer unique; write it $\big(a_{Li}(w,r),a_{Ki}(w,r)\big)$, the unit input requirements, so $c_i=wa_{Li}+ra_{Ki}$ with $a_{Li},a_{Ki}\gt 0$. So the input ratio $k_i=a_{Ki}/a_{Li}$ is well defined and positive. Because the minimizer is unique and depends continuously on $(w,r)$, $c_i$ is continuously differentiable on $(0,\infty)^2$ (Danskin's theorem); this differentiability is the hypothesis of Shephard's lemma, which then gives $\partial c_i/\partial w=a_{Li}$ and $\partial c_i/\partial r=a_{Ki}$.
- **Factor intensity.** Good 1 is capital intensive, with no factor-intensity reversals, if

    $$\frac{a_{K1}(w,r)}{a_{L1}(w,r)}\gt \frac{a_{K2}(w,r)}{a_{L2}(w,r)}\quad\text{for all }w,r\gt 0.$$

- **Competition.** At goods prices $(p_1,p_2)$, country $c$ has factor prices $(w^c,r^c)$ with $w^c,r^c\gt 0$ and outputs $(y^c_1,y^c_2)$ with $y^c_i\ge 0$ such that $p_i\le c_i(w^c,r^c)$ for each good, with equality for each good with $y^c_i\gt 0$, and factor markets clear:

    $$a_{L1}(w^c,r^c)\,y^c_1+a_{L2}(w^c,r^c)\,y^c_2=L^c,\qquad a_{K1}(w^c,r^c)\,y^c_1+a_{K2}(w^c,r^c)\,y^c_2=K^c.$$

    Country $c$'s *diversification cone* is the set of relative prices $p=p_1/p_2$ at which it has such an equilibrium with $y^c_1,y^c_2\gt 0$.
- **Preferences and demand.** Consumers in both countries share a continuous, strictly increasing, homothetic utility function, and their demand is single-valued and interior in a common way: there is a continuous, strictly decreasing function $R_D:(0,\infty)\to(0,\infty)$ such that at goods prices $p_1,p_2\gt 0$ and any positive income, the utility-maximizing bundle $(D_1,D_2)$ is unique, has $D_1,D_2\gt 0$, and satisfies $D_1/D_2=R_D(p_1/p_2)$. Homotheticity alone does not give this: with utility $x_1+x_2$ at prices $p_1=p_2=1$ and income $4$, both $(1,3)$ and $(3,1)$ are optimal. Country $c$'s demand $D^c=(D^c_1,D^c_2)$ maximizes this utility subject to the budget constraint

    $$p_1D^c_1+p_2D^c_2\le w^cL^c+r^cK^c,$$

    which holds with equality because utility is strictly increasing. By zero profits and full employment, national income equals the value of output, $w^cL^c+r^cK^c=p_1y^c_1+p_2y^c_2$, and it is positive. In autarky each country's goods markets clear, $D^c=y^c$.
- **Abundance.** Country $H$ is capital abundant in the *physical* sense if $K^H/L^H\gt K^F/L^F$, and in the *price* sense if its autarky factor-price ratios satisfy $(r/w)^H_{\mathrm{aut}}\lt (r/w)^F_{\mathrm{aut}}$.

A country is *incompletely specialized* when it produces both goods in positive amounts. *Free trade* means both countries face the same goods prices $(p_1,p_2)$, there are no transport costs or trade taxes, and world markets for both goods clear: $D^H_i+D^F_i=y^H_i+y^F_i$ for $i=1,2$.

## Remarks

On this page and the pages that use it, good 1 is the capital-intensive good. The Stolper–Samuelson magnification pages in the neighboring Stolper–Samuelson topic label the goods the other way, with good 2 capital intensive, so results quoted from there apply here with the two goods swapped.

## Sources

- Ronald W. Jones, *Heckscher–Ohlin Trade Theory*, in Steven N. Durlauf and Lawrence E. Blume (eds.), *The New Palgrave Dictionary of Economics*, 2nd edition, Palgrave Macmillan, 2008, [doi:10.1057/978-1-349-95121-5_1116-2](https://doi.org/10.1057/978-1-349-95121-5_1116-2), p. 2, for the two-country, two-good, two-factor model with shared constant-returns technology, internationally immobile factors, and the physical and autarky factor-price definitions of relative factor abundance.
- Ronald W. Jones, *Factor Proportions and the Heckscher-Ohlin Theorem*, *The Review of Economic Studies* 24(1):1–10, 1956, [doi:10.2307/2296232](https://doi.org/10.2307/2296232), for the two-by-two model; no section locator is given because the article was not read (not read; unverified).
- Paul A. Samuelson, *International Trade and the Equalisation of Factor Prices*, *The Economic Journal* 58(230):163–184, 1948, [doi:10.2307/2225933](https://doi.org/10.2307/2225933), Section III (p. 164), for the two-region, two-commodity, two-factor model with perfectly immobile factors and common constant-returns production functions in both regions.
