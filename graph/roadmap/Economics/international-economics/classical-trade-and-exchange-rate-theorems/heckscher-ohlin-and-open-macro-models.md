# Heckscher–Ohlin and Open-Economy Macro Models

This page fixes three models used by the theorems in this folder.

## Heckscher–Ohlin model

There are two countries $H$ and $F$, two goods $i\in\{1,2\}$, and two factors, labor $L$ and capital $K$. Country $c\in\{H,F\}$ has endowment $(K^c,L^c)$ with $K^c,L^c\gt 0$. Factors move freely between the two sectors of a country and do not move between countries.

- **Technology.** Both countries share production functions $y_i=f_i(K_i,L_i)$ that are increasing, strictly quasi-concave, and homogeneous of degree one. The unit cost function is

    $$c_i(w,r)=\min\{wL_i+rK_i : f_i(K_i,L_i)\ge 1\},$$

    and $a_{Li}(w,r)$, $a_{Ki}(w,r)$ denote the cost-minimizing unit input requirements, so $c_i=wa_{Li}+ra_{Ki}$.
- **Factor intensity.** Good 1 is capital intensive, with no factor-intensity reversals, if

    $$\frac{a_{K1}(w,r)}{a_{L1}(w,r)}\gt \frac{a_{K2}(w,r)}{a_{L2}(w,r)}\quad\text{for all }w,r\gt 0.$$

- **Competition.** In equilibrium $p_i\le c_i(w,r)$ for each good, with equality for each good produced in positive quantity, and factor markets clear: $a_{L1}y_1+a_{L2}y_2=L^c$ and $a_{K1}y_1+a_{K2}y_2=K^c$.
- **Preferences and demand.** Consumers in both countries have identical homothetic preferences, represented by a common utility function. Country $c$'s demand $D^c=(D^c_1,D^c_2)$ maximizes this utility subject to the budget constraint

    $$p_1D^c_1+p_2D^c_2\le w^cL^c+r^cK^c,$$

    where $(w^c,r^c)$ are country $c$'s factor prices and $(y^c_1,y^c_2)$ its outputs; by zero profits and full employment, national income equals the value of output, $w^cL^c+r^cK^c=p_1y^c_1+p_2y^c_2$. By homotheticity, relative demand $D^c_1/D^c_2$ is a common function of the relative price $p=p_1/p_2$. In autarky each country's goods markets clear, $D^c=y^c$.
- **Abundance.** Country $H$ is capital abundant in the *physical* sense if $K^H/L^H\gt K^F/L^F$, and in the *price* sense if its autarky factor-price ratios satisfy $(r/w)^H_{\mathrm{aut}}\lt (r/w)^F_{\mathrm{aut}}$.

A country is *incompletely specialized* when it produces both goods in positive amounts. *Free trade* means both countries face the same goods prices $(p_1,p_2)$, there are no transport costs or trade taxes, and world markets for both goods clear.

## Two-good trade model with border taxes

A competitive economy produces and consumes an exportable good $x$ and an importable good $m$ and trades at world prices $p^*_x,p^*_m\gt 0$, which are either fixed or determined by a foreign offer curve that depends only on world prices. Producers choose $y=(y_x,y_m)$ in a convex production set $Y$ to maximize $p_xy_x+p_my_m$ at domestic prices $(p_x,p_m)$. A representative consumer chooses $c=(c_x,c_m)$ to maximize utility subject to

$$p_xc_x+p_mc_m\le p_xy_x+p_my_m+T,$$

where $T$ is tax revenue returned lump sum. Trade is balanced at world prices:

$$p^*_x(y_x-c_x)=p^*_m(c_m-y_m).$$

An *ad valorem import tariff* at rate $t\gt 0$ gives domestic prices $(p_x,p_m)=(p^*_x,(1+t)p^*_m)$ and revenue $T=tp^*_m(c_m-y_m)$. An *ad valorem export tax* at rate $t$ gives domestic prices $(p_x,p_m)=(p^*_x/(1+t),p^*_m)$ and revenue $T=\frac{t}{1+t}p^*_x(y_x-c_x)$.

## Sticky-price monetary model of a small open economy

All variables except interest rates are logarithms: $e$ is the exchange rate (domestic currency per unit of foreign currency), $p$ the domestic price level, $m$ the money supply, $y$ fixed full-employment output, and $u$ a demand shift; $r$ is the domestic and $r^*$ the foreign interest rate. The parameters $\lambda,\phi,\delta,\sigma,\pi$ are positive and $\gamma$ is a real constant.

- Money market: $m-p=-\lambda r+\phi y$.
- Uncovered interest parity: $r=r^*+x$, where $x$ is expected depreciation.
- Regressive expectations: $x=\theta(\bar e-e)$ with $\theta\gt 0$, where $\bar e$ is the long-run exchange rate.
- Price adjustment: $\dot p=\pi\big(u+\delta(e-p)-\sigma r+(\gamma-1)y\big)$.

The price level $p$ is predetermined at each instant, while $e$ and $r$ can jump. The long-run equilibrium $(\bar p,\bar e)$ is the rest point with $\dot p=0$ and $r=r^*$. Expectations are *perfect foresight* when $\theta$ equals the rate at which $e$ actually converges to $\bar e$.

## Sources

- Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", *The Review of Economic Studies* 24(1):1–10, 1956, [doi:10.2307/2296232](https://doi.org/10.2307/2296232).
- A. P. Lerner, "The Symmetry between Import and Export Taxes", *Economica* 3(11):306–313, 1936, [doi:10.2307/2549223](https://doi.org/10.2307/2549223).
- Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", *Journal of Political Economy* 84(6):1161–1176, 1976, [doi:10.1086/260506](https://doi.org/10.1086/260506).
