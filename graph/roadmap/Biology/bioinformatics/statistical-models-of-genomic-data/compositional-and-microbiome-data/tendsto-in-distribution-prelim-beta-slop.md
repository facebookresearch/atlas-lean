# Asymptotic normality of a preliminary slope estimator

Let $\mu$ be a probability
measure. For each sample size $n$ let $X_n$ be an $n\times p$ design matrix whose column $k_0$ is
the intercept ($x_{n,ik_0}=1$), with $X_n^{\mathsf T}X_n$ invertible for all large $n$, and write
$B_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}$. Let the log observed counts be

$$o_{n,ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij},$$

with log sampling fractions $s_{n,i}$, fixed log efficiencies $c_j$ and fixed coefficients $b_j$.
Fix a taxon $j$ and a covariate $k\ne k_0$, and suppose:

* for every $n$ the errors $e_{n,1j},\dots,e_{n,nj}$ are independent with $\mathbb E(e_{n,ij})=0$;
  errors of different taxa may be dependent;
* for some $\eta>0$ the errors have finite moments of order $2+\eta$, with
  $\mathbb E|e_{n,ij}|^{2+\eta}\le M$ for one constant $M$;
* their variances $\sigma^2_{n,ij}=\operatorname{Var}(e_{n,ij})$ satisfy
  $\sigma^2_{n,ij}\ge\sigma_0$ for one constant $\sigma_0>0$;
* no sample dominates the slope: for every $\varepsilon>0$, for all large $n$,
  $(B_n)_{ki}^2\le\varepsilon\sum_{i'}(B_n)_{ki'}^2$ for every sample $i$.

Let $\beta_{jk}^*$ be the preliminary estimator from the sample-centered log counts,
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}(s_n-\bar s_n)$ the common shift, and

$$\Sigma_{n,j}=(X_n^{\mathsf T}X_n)^{-1}
\Bigl(\sum_i\sigma^2_{n,ij}\,x_{n,i}x_{n,i}^{\mathsf T}\Bigr)(X_n^{\mathsf T}X_n)^{-1}$$

the sandwich matrix. Then, as $n\to\infty$ with the taxa fixed,

$$\frac{\beta_{jk}^*-(b_{jk}+\delta_{n,k})}{\sqrt{(\Sigma_{n,j})_{kk}}}\to N(0,1)
\quad\text{in distribution}.$$

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (8) and (9), for one slope coordinate; the source's unstated regularity conditions are replaced by the explicit hypotheses of this statement, and the limit in equation (9) by the sandwich matrix at each sample size.
