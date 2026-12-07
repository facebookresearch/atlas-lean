# Consistency of the preliminary coefficient estimators

Let $\mu$ be a probability
measure. For each sample size $n$ let $X_n$ be an $n\times p$ design matrix whose column $k_0$ is
the intercept ($x_{n,ik_0}=1$), with $X_n^{\mathsf T}X_n$ invertible for all large $n$ and every
diagonal entry of $(X_n^{\mathsf T}X_n)^{-1}$ tending to $0$. Let the log observed counts be

$$o_{n,ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij},$$

with log sampling fractions $s_{n,i}$, fixed log efficiencies $c_j$ and fixed coefficients $b_j$.
Fix a taxon $j$ and suppose that for every $n$ the errors $e_{n,1j},\dots,e_{n,nj}$ are
independent and square-integrable, with $\mathbb E(e_{n,ij})=0$ and
$\operatorname{Var}(e_{n,ij})\le C$ for one constant $C$; errors of different taxa may be
dependent. Let $\beta_j^*$ be the preliminary estimator of taxon $j$ from the sample-centered log
counts, $\beta_{n,j}=b_j-(\bar x_n^{\mathsf T}b_j)e_{k_0}$ the centered coefficients, and
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}(s_n-\bar s_n)$ the common shift. Then, as
$n\to\infty$ with the taxa fixed,

$$\beta_j^*-(\beta_{n,j}+\delta_n)\to0\quad\text{in probability}.$$

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (12); the source's unstated regularity conditions are replaced by the explicit hypotheses of this statement.
