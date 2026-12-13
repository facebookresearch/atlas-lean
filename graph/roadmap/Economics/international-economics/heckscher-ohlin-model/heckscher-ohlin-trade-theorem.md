# Heckscher–Ohlin trade theorem

A country exports the good that uses its abundant factor intensively. Precisely, work in the [Heckscher–Ohlin two-by-two model](heckscher-ohlin-two-by-two-model.md) with good 1 capital intensive and no factor-intensity reversals, identical homothetic preferences with strictly decreasing relative demand, and both countries incompletely specialized in autarky and in free trade. Suppose $H$ is capital abundant in the physical sense:

$$\frac{K^H}{L^H}\gt \frac{K^F}{L^F}.$$

Then:

1. autarky relative prices satisfy $p^H_{\mathrm{aut}}\lt p^F_{\mathrm{aut}}$, where $p=p_1/p_2$, and $H$ is also capital abundant in the price sense;
2. in every free-trade equilibrium, $H$ exports the capital-intensive good and imports the labor-intensive good:

    $$y^H_1-D^H_1\gt 0\quad\text{and}\quad y^H_2-D^H_2\lt 0.$$

## Depends on

- [Heckscher–Ohlin two-by-two model](heckscher-ohlin-two-by-two-model.md)

## Proof depends on

- [Shephard's lemma for unit cost functions](../stolper-samuelson-theorem/has-fderiv-at.md)

## Expansion

1. **Goods prices determine factor prices.** For an incompletely specialized country, zero profits give $p=c_1(w,r)/c_2(w,r)=c_1(\omega,1)/c_2(\omega,1)$ with $\omega=w/r$, by homogeneity of degree one. By Shephard's lemma, $\frac{d}{d\omega}\ln c_i(\omega,1)=a_{Li}/c_i=1/(\omega+k_i)$ with $k_i=a_{Ki}/a_{Li}$, so

    $$\frac{d}{d\omega}\ln\frac{c_1(\omega,1)}{c_2(\omega,1)}=\frac{1}{\omega+k_1}-\frac{1}{\omega+k_2}\lt 0,$$

    since $k_1\gt k_2$. Hence $r/w$ is a strictly increasing function of $p$.
2. **Relative supply.** At fixed $p$ the input ratios $k_i$ are fixed, with $k_1\gt k_2$. Solving the full-employment equations with $k=K/L\in(k_2,k_1)$ gives

    $$\frac{y_1}{y_2}=\frac{a_{L2}}{a_{L1}}\cdot\frac{k-k_2}{k_1-k},$$

    which is strictly increasing in $k$ (the Rybczynski effect). Relative supply is also nondecreasing in $p$. Hence at every $p$ the relative supply of good 1 is larger in $H$ than in $F$.
3. **Autarky.** Relative demand $\rho(p)=D_1/D_2$ is common to both countries and strictly decreasing. The autarky price equates relative supply and $\rho$, so $p^H_{\mathrm{aut}}\lt p^F_{\mathrm{aut}}$; step 1 then gives $(r/w)^H_{\mathrm{aut}}\lt (r/w)^F_{\mathrm{aut}}$.
4. **Free trade.** World market clearing places the free-trade price $p^w$ strictly between the autarky prices. At $p^w\gt p^H_{\mathrm{aut}}$, the relative supply of $H$ exceeds its relative demand, $y^H_1/y^H_2\gt \rho(p^w)=D^H_1/D^H_2$. Balanced trade, $p_1(y^H_1-D^H_1)+p_2(y^H_2-D^H_2)=0$, then forces $y^H_1\gt D^H_1$ and $y^H_2\lt D^H_2$.
5. Jones (1956) compares the physical and price definitions of factor abundance; under identical homothetic preferences they agree, which is the content of item 1.

## Sources

- Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", *The Review of Economic Studies* 24(1):1–10, 1956, [doi:10.2307/2296232](https://doi.org/10.2307/2296232).
