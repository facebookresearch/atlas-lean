# Samuelson's factor price equalization theorem

Free trade in goods alone equalizes factor prices across countries. Precisely, work in the [Heckscher–Ohlin two-by-two model](heckscher-ohlin-two-by-two-model.md) with identical constant-returns technologies in both countries, strictly positive goods and factor prices, and good 1 capital intensive with no factor-intensity reversals. Suppose both countries face the same goods prices $(p_1,p_2)$ under free trade and both are incompletely specialized. Then wages and rental rates are equal across countries:

$$w^H=w^F\quad\text{and}\quad r^H=r^F.$$

## Depends on

- [Heckscher–Ohlin two-by-two model](heckscher-ohlin-two-by-two-model.md)

## Proof depends on

- [Shephard's lemma for unit cost functions](../stolper-samuelson-theorem/has-fderiv-at.md)

## Expansion

1. **Zero profits.** Incomplete specialization gives $p_i=c_i(w^c,r^c)$ for $i=1,2$ and $c=H,F$, with $w^c,r^c\gt 0$.
2. **Homogeneity.** Each $c_i$ is homogeneous of degree one, so $c_i(w,r)=r\,c_i(\omega,1)$ with $\omega=w/r\gt 0$.
3. **Monotone cost ratio.** On the model page, strict quasi-concavity gives a unique cost-minimizing input vector, so $c_i$ is continuously differentiable on $(0,\infty)^2$; this is the differentiability hypothesis of the linked Shephard lemma, which then identifies the derivative of $c_i$ with the unit input requirements. Essential inputs give $a_{Li},a_{Ki}\gt 0$, so $c_i(\omega,1)=a_{Li}(\omega+k_i)\gt 0$ with $k_i=a_{Ki}/a_{Li}\gt 0$, and

    $$\frac{d}{d\omega}\ln\frac{c_1(\omega,1)}{c_2(\omega,1)}=\frac{a_{L1}}{c_1}-\frac{a_{L2}}{c_2}=\frac{1}{\omega+k_1}-\frac{1}{\omega+k_2}\lt 0,$$

    since $k_1\gt k_2$ for every $\omega$. So the continuous function $\omega\mapsto c_1(\omega,1)/c_2(\omega,1)$ is strictly decreasing, and $p_1/p_2$ determines $\omega$ uniquely.
4. **Levels.** Given $\omega$, the condition $p_2=r\,c_2(\omega,1)$ determines $r$, and then $w=\omega r$. So the unit-cost map $(w,r)\mapsto(c_1(w,r),c_2(w,r))$ is injective on $w,r\gt 0$, and this injectivity is the key fact: both countries solve the same equations, so they have the same $(w,r)$. Samuelson (1948) gives this argument.
5. **More goods and factors.** With as many goods as factors, the same argument needs the unit-cost map to be injective on the whole positive orthant, which is a global univalence question. Gale and Nikaido (1965) prove that a differentiable map of a closed rectangular region of $\mathbb{R}^n$ into $\mathbb{R}^n$ whose Jacobian matrix is a P-matrix (all principal minors positive) at every point is injective.

## Sources

- Paul A. Samuelson, *International Trade and the Equalisation of Factor Prices*, *The Economic Journal* 58(230):163–184, 1948, [doi:10.2307/2225933](https://doi.org/10.2307/2225933), Section VI, proposition (1) (pp. 169–170), and Section VIII (pp. 172–175): with each country producing both goods, equal goods-price ratios force equal factor-price ratios and factor proportions, which completes the proof on p. 175.
- Paul A. Samuelson, *International Factor-Price Equalisation Once Again*, *The Economic Journal* 59(234):181–197, 1949, [doi:10.2307/2226683](https://doi.org/10.2307/2226683), for the further two-by-two argument; no section locator is given because the article was not read (not read; unverified).
- David Gale and Hukukane Nikaido, *The Jacobian Matrix and Global Univalence of Mappings*, *Mathematische Annalen* 159(2):81–93, 1965, [doi:10.1007/BF01360282](https://doi.org/10.1007/BF01360282), for the univalence theorem on closed rectangular regions quoted in step 5; no theorem locator is given because the article was not read (not read; unverified).
