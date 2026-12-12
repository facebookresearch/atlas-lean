# Model

For $M_C > 0$ causal variants and $M_T > 0$ score
SNPs, populations indexed by $l \in \{0, 1\}$ (the source's populations $1, 2$), the data are:

* a probability measure $\mu$ on a space $\Omega$ of effect draws and, for $j < M_C$, effects
  $\beta_j = (\beta_{j,0}, \beta_{j,1}) \colon \Omega \to \mathbb{R}^2$ that are independent
  across $j$, square integrable in each coordinate, and each with the centered bivariate normal
  law whose covariance matrix (`effectCovariance`) has entries $h_l^2/M_C$ on the diagonal and
  $\rho\,h_0 h_1/M_C$ off it, a matrix assumed positive semidefinite;
* reals $h_0, h_1$ with $0 \le h_l$, $h_l^2 \le 1$ and $h_0 > 0$, and a real $\rho$ with
  $-1 \le \rho \le 1$;
* for each population $l$, a probability measure $\nu_l$ on a space $\Xi$ of individuals;
* minor-allele frequencies $p_{k,l}$ of the score SNPs and $p^{(c)}_{j,l}$ of the causal
  variants, each in $(0, 1/2]$;
* minor-allele counts $x_{j,l} \colon \Xi \to \mathbb{R}$ of the causal variants and
  $d_{k,l} \colon \Xi \to \mathbb{R}$ of the score SNPs that, under $\nu_l$, lie in
  $\{0, 1, 2\}$ almost surely, are square integrable, and have means $2p^{(c)}_{j,l}$ and
  $2p_{k,l}$ and variances $2p^{(c)}_{j,l}(1-p^{(c)}_{j,l})$ and $2p_{k,l}(1-p_{k,l})$;
* residuals $e_l \colon \Xi \to \mathbb{R}$, square integrable under $\nu_l$, with covariance
  $0$ with every $x_{j,l}$ and every $d_{k,l}$ and with variance $1 - h_l^2$;
* LD correlations $r_{jk,l}$, each equal to the covariance under $\nu_l$ of the standardized
  genotypes (`standardizedGenotype`) of causal variant $j$ and score SNP $k$;

such that, in each population, the standardized genotypes of two distinct score SNPs have
covariance $0$ under $\nu_l$, and $\sum_k \sum_j r_{jk,0}^2 > 0$.
