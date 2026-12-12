# Maximal thresholded Kendall tau colocalization statistic

**Setting.** Let $n\ge2$ and let $(X_1,Y_1),\dots,(X_n,Y_n)$ be finite real pairs, with order statistics $X_{(1)}\le\dots\le X_{(n)}$ and $Y_{(1)}\le\dots\le Y_{(n)}$. Write $\kappa\big((x,y),(x',y')\big)=\operatorname{sign}(x-x')\operatorname{sign}(y-y')$ for the [Kendall tau sign-product kernel](../../../../../Probability/nonparametric-survival/kendall-tau-a/kendall-tau-kernel.md), with $\operatorname{sign}0=0$, so a pair tied in either coordinate contributes $0$. For $I\subseteq\{1,\dots,n\}$ with $m=|I|\ge2$ let

$$\tau_I=\frac{1}{m(m-1)}\sum_{i,j\in I,\ i\ne j}\kappa\big((X_i,Y_i),(X_j,Y_j)\big).$$

**Thresholded scores.** For thresholds $t_X,t_Y\in\mathbb{R}$ let $K(t_X,t_Y)=\{i: X_i\ge t_X,\ Y_i\ge t_Y\}$ and $m=|K(t_X,t_Y)|$. The standardized score, with values in $\mathbb{R}\cup\{-\infty\}$, is

$$Z(t_X,t_Y)=\tau_{K(t_X,t_Y)}\sqrt{\frac{9m(m-1)}{2(2m+5)}}\quad\text{if } m\ge2,\qquad Z(t_X,t_Y)=-\infty\quad\text{if } m\le1 .$$

**Definition.** The **maximal thresholded Kendall tau statistic** is

$$\tau^*=\max_{t_X\ge X_{(\lfloor n/2\rfloor)},\ t_Y\ge Y_{(\lfloor n/2\rfloor)}} Z(t_X,t_Y)=\max_{j,k\in\{\lfloor n/2\rfloor,\dots,n\}} Z\big(X_{(j)},Y_{(k)}\big),$$

a maximum over finitely many retained sets. The two expressions agree because $K(t_X,t_Y)$ changes only at data values. For $n\ge3$, using the natural logarithm so that $\log\log n>0$, let

$$R_n=\big\{\lfloor n-(1+1/\log\log n)^{j}\rfloor : j\in\mathbb{N}_{+}\big\}\cap\{\lfloor n/2\rfloor,\dots,n\},\qquad \tau^*_{\rm app}=\max_{j,k\in R_n} Z\big(X_{(j)},Y_{(k)}\big),$$

with the convention that a maximum over the empty set is $-\infty$, so that $\tau^*_{\rm app}\le\tau^*$.

## Expansion

*Finiteness.* Since $\lfloor n/2\rfloor\ge1$, the lowest admissible thresholds keep at least $n-\lfloor n/2\rfloor+1$ indices in each coordinate, so their intersection has at least $n-2\lfloor n/2\rfloor+2\ge2$ elements, even with ties. So $\tau^*$ is a real number for every $n\ge2$. The grid statistic can be $-\infty$. Under the natural logarithm, $R_n$ is empty for $3\le n\le5$, $R_6=\{3\}$, $R_{20}=\{13,16,18\}$ and $R_{100}=\{66,79,87,92,95,97,98\}$. The grid is an asymptotic device.

*Invariance.* Applying a strictly increasing map to the $X$ coordinates, or to the $Y$ coordinates, changes neither the signs, nor the retained sets at order-statistic thresholds, nor any score, so $\tau^*$ and $\tau^*_{\rm app}$ are unchanged. A merely nondecreasing map can create ties and change them.

*Null variance and the searched maximum.* Let the pairs be i.i.d. with continuous marginals and independent coordinates, and fix a threshold pair independently of the data. Write $M=|K(t_X,t_Y)|$. For each $m\ge2$ with $\mathbb P(M=m)>0$, conditional on $M=m$ the statistic $\tau_K$ has mean $0$ and variance $2(2m+5)/(9m(m-1))$. This is what the normalizing factor reflects. The statement concerns one threshold pair. The maximum $\tau^*$ over thresholds has a different null distribution; the source gives no closed form for it and estimates it by Monte Carlo, recomputing $\tau^*$ after shuffling one coordinate. With ties the sign convention above is kept, and this variance is not asserted.

*Computation and the grid.* Exact evaluation scans $O(n^2)$ threshold pairs with an $O(n\log n)$ Kendall evaluation each, for $O(n^3\log n)$ in total. The grid indices are nearly geometric, which makes the cost nearly linear in $n$. The manuscript remarks, without a written proof, that a careful inspection of the proof of its Theorem 1 shows that a test using $\tau^*_{\rm app}$ remains consistent and optimal under that theorem's condition. No equality of finite-sample power is claimed. The motivation in the source is that Pearson's correlation and Manders' split coefficients are linear statistics of particular monotone transforms of the intensities, whereas $\tau^*$ depends only on ranks within the retained set.

Statement prerequisites:

- [Kendall tau sign-product kernel](../../../../../Probability/nonparametric-survival/kendall-tau-a/kendall-tau-kernel.md)

## Sources

- Shulei Wang, Ellen T. Arena, Kevin W. Eliceiri and Ming Yuan, "Automated and Robust Quantification of Colocalization in Dual-Color Fluorescence Microscopy: A Nonparametric Statistical Approach", *IEEE Transactions on Image Processing* 27 (2018), 622–636, <https://doi.org/10.1109/tip.2017.2763821>. Locators refer to the manuscript arXiv:1710.00965v1 (2017), <https://doi.org/10.48550/arXiv.1710.00965>: Section II (pp. 2–3) for Kendall tau, the thresholded tau with the convention for at most one retained pair, the null variance and the definition of $\tau^*$; Section III-A (p. 3) for the absence of a closed-form null law and Monte Carlo evaluation; Section III-B (p. 4) for equation (5), the cost $O(n^3\log n)$, the grid $R_n$, equation (6) and the remark on $\tau^*_{\rm app}$; Algorithm 1 (p. 5).
