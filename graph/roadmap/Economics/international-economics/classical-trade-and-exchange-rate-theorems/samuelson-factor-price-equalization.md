# Samuelson's Factor Price Equalization Theorem

Free trade in goods alone equalizes factor prices across countries.

## Statement

Work in the [Heckscher–Ohlin model](heckscher-ohlin-and-open-macro-models.md) with identical constant-returns technologies in both countries and good 1 capital intensive with no factor-intensity reversals. Suppose both countries face the same goods prices $(p_1,p_2)$ under free trade and both are incompletely specialized. Then wages and rental rates are equal across countries:

$$w^H=w^F\quad\text{and}\quad r^H=r^F.$$

The key fact is that the unit-cost map $(w,r)\mapsto(c_1(w,r),c_2(w,r))$ is injective on $w,r\gt 0$.

## Depends on

- [Heckscher–Ohlin and Open-Economy Macro Models](heckscher-ohlin-and-open-macro-models.md)

## Proof depends on

- [Heckscher–Ohlin and Open-Economy Macro Models](heckscher-ohlin-and-open-macro-models.md)
- [Stolper–Samuelson magnification: the rental rises and the wage falls](../stolper-samuelson-theorem/rental-magnified-wage-falls.md)

## Expansion

1. **Zero profits.** Incomplete specialization gives $p_i=c_i(w^c,r^c)$ for $i=1,2$ and $c=H,F$.
2. **Homogeneity.** Each $c_i$ is homogeneous of degree one, so $c_i(w,r)=r\,c_i(\omega,1)$ with $\omega=w/r$.
3. **Monotone cost ratio.** By Shephard's lemma,

    $$\frac{d}{d\omega}\ln\frac{c_1(\omega,1)}{c_2(\omega,1)}=\frac{a_{L1}}{c_1}-\frac{a_{L2}}{c_2}=\frac{1}{\omega}\Big(\frac{\omega}{\omega+k_1}-\frac{\omega}{\omega+k_2}\Big)\lt 0,$$

    where $k_i=a_{Ki}/a_{Li}$ and $k_1\gt k_2$ for every $\omega$. So $p_1/p_2$ determines $\omega$ uniquely.
4. **Levels.** Given $\omega$, the condition $p_2=r\,c_2(\omega,1)$ determines $r$, and then $w=\omega r$. Both countries solve the same equations, so they have the same $(w,r)$. Samuelson (1948, 1949) gives this argument; the many-good version uses a global univalence theorem.

## Sources

- Paul A. Samuelson, "International Trade and the Equalisation of Factor Prices", *The Economic Journal* 58(230):163–184, 1948, [doi:10.2307/2225933](https://doi.org/10.2307/2225933).
- Paul A. Samuelson, "International Factor-Price Equalisation Once Again", *The Economic Journal* 59(234):181–197, 1949, [doi:10.2307/2226683](https://doi.org/10.2307/2226683).
