# Heckscher–Ohlin two-by-two model

The Heckscher–Ohlin model has two countries $H$ and $F$, two goods $i\in\{1,2\}$, and two factors, labor $L$ and capital $K$. Country $c\in\{H,F\}$ has endowment $(K^c,L^c)$ with $K^c,L^c\gt 0$. Factors move freely between the two sectors of a country and do not move between countries.

- **Technology.** Both countries share production functions $y_i=f_i(K_i,L_i)$ that are increasing, strictly quasi-concave, and homogeneous of degree one. The unit cost function is

    $$c_i(w,r)=\min\{wL_i+rK_i : f_i(K_i,L_i)\ge 1\},$$

    and $a_{Li}(w,r)$, $a_{Ki}(w,r)$ denote the cost-minimizing unit input requirements, so $c_i=wa_{Li}+ra_{Ki}$.
- **Factor intensity.** Good 1 is capital intensive, with no factor-intensity reversals, if

    $$\frac{a_{K1}(w,r)}{a_{L1}(w,r)}\gt \frac{a_{K2}(w,r)}{a_{L2}(w,r)}\quad\text{for all }w,r\gt 0.$$

- **Competition.** At goods prices $(p_1,p_2)$, country $c$ has factor prices $(w^c,r^c)$ and outputs $(y^c_1,y^c_2)$ with $y^c_i\ge 0$ such that $p_i\le c_i(w^c,r^c)$ for each good, with equality for each good with $y^c_i\gt 0$, and factor markets clear:

    $$a_{L1}(w^c,r^c)\,y^c_1+a_{L2}(w^c,r^c)\,y^c_2=L^c,\qquad a_{K1}(w^c,r^c)\,y^c_1+a_{K2}(w^c,r^c)\,y^c_2=K^c.$$

- **Preferences and demand.** Consumers in both countries have identical homothetic preferences, represented by a common utility function. Country $c$'s demand $D^c=(D^c_1,D^c_2)$ maximizes this utility subject to the budget constraint

    $$p_1D^c_1+p_2D^c_2\le w^cL^c+r^cK^c.$$

    By zero profits and full employment, national income equals the value of output, $w^cL^c+r^cK^c=p_1y^c_1+p_2y^c_2$. By homotheticity, relative demand $D^c_1/D^c_2$ is a common function of the relative price $p=p_1/p_2$. In autarky each country's goods markets clear, $D^c=y^c$.
- **Abundance.** Country $H$ is capital abundant in the *physical* sense if $K^H/L^H\gt K^F/L^F$, and in the *price* sense if its autarky factor-price ratios satisfy $(r/w)^H_{\mathrm{aut}}\lt (r/w)^F_{\mathrm{aut}}$.

A country is *incompletely specialized* when it produces both goods in positive amounts. *Free trade* means both countries face the same goods prices $(p_1,p_2)$, there are no transport costs or trade taxes, and world markets for both goods clear: $D^H_i+D^F_i=y^H_i+y^F_i$ for $i=1,2$.

## Remarks

On this page and the pages that use it, good 1 is the capital-intensive good. The Stolper–Samuelson magnification pages in the neighboring Stolper–Samuelson topic label the goods the other way, with good 2 capital intensive, so results quoted from there apply here with the two goods swapped.

## Sources

- Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", *The Review of Economic Studies* 24(1):1–10, 1956, [doi:10.2307/2296232](https://doi.org/10.2307/2296232).
