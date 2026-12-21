# Unbiasedness of the haplotype-count estimator of the squared linkage disequilibrium

Let the haplotype counts $(n_{AB},n_{Ab},n_{aB},n_{ab})$ have the multinomial law with $n\ge4$ trials and cell probabilities $f=(f_{AB},f_{Ab},f_{aB},f_{ab})$ on the probability simplex, the law of $n$ independent haplotypes drawn from the population. Then the haplotype-count estimator satisfies

$$\mathbb E\bigl[\widehat{D^2}\bigr]=\bigl(f_{AB}f_{ab}-f_{Ab}f_{aB}\bigr)^2=D^2\qquad\text{for every }f .$$

Proof. For multinomial counts $X$ with $n$ trials and cell probabilities $p$, and nonnegative integers $k_i$ with $k=\sum_ik_i\le n$, the falling factorial moments are

$$\mathbb E\Bigl[\prod_i X_i(X_i-1)\cdots(X_i-k_i+1)\Bigr]=n(n-1)\cdots(n-k+1)\prod_i p_i^{k_i},$$

because the product counts ordered $k$-tuples of distinct draws whose first $k_1$ entries fall in cell $1$, the next $k_2$ in cell $2$, and so on; there are $n(n-1)\cdots(n-k+1)$ ordered tuples of distinct draws and each has these cells with probability $\prod_ip_i^{k_i}$. Applying this with $k=4$ to the exponent patterns $(2,0,0,2)$, $(0,2,2,0)$ and $(1,1,1,1)$ gives expectations $f_{AB}^2f_{ab}^2$, $f_{Ab}^2f_{aB}^2$ and $f_{AB}f_{Ab}f_{aB}f_{ab}$ for the three terms of the estimator, and their combination is the expansion $D^2=f_{AB}^2f_{ab}^2+f_{Ab}^2f_{aB}^2-2f_{AB}f_{Ab}f_{aB}f_{ab}$.

The identity is exact for every sample size $n\ge4$; it is not a large-sample statement. For comparison, the plug-in square $\bigl((n_{AB}n_{ab}-n_{Ab}n_{aB})/n^2\bigr)^2$ is biased: for $n=6$ and $f=(0.4,0.1,0.2,0.3)$ its expectation is $31/2160\approx0.01435$, while $D^2=0.01$. Unbiasedness concerns $D^2$ only; a ratio such as $\widehat{D^2}$ divided by an unbiased estimate of $f_A(1-f_A)f_B(1-f_B)$ is not an unbiased estimator of $r^2$.

## Depends on

- [Haplotype-count estimator of the squared linkage disequilibrium](haplotype-count-estimator-of-squared-linkage-disequilibrium.md)
- [Linkage disequilibrium of a two-locus gamete law](../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md)
- [Multinomial mass function](../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real.md)

## Sources

- [Unbiased Estimation of Linkage Disequilibrium from Unphased Data](<https://doi.org/10.1093/molbev/msz265>), Materials and Methods, 'Estimating Statistics from Phased Data' (unbiased D^2-hat display) and the general unbiased-estimator construction of eq. (5); Results, 'Estimating LD from Data' and Fig. 1A-B; Discussion, 'Challenges of Estimating r2'; A. P. Ragsdale and S. Gravel, Mol. Biol. Evol. 37 (2020) 923-932. Unbiasedness of the phased D^2 estimator for any sample size, the upward bias of the squared covariance estimate, and that the ratio estimator of r^2 remains biased.
