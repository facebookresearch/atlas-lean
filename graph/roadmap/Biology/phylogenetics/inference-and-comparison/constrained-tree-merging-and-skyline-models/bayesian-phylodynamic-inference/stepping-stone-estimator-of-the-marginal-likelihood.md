# Stepping-stone estimator of the marginal likelihood

Let $\pi$ be a probability measure on a measurable parameter space $\Theta$, for example the measure given by a **proper** prior density. In a phylogenetic model the parameter $\theta$ includes the tree. For fixed data $D$, let the likelihood $L(\theta)=p(D\mid\theta)$ be a nonnegative, real-valued, measurable function on $\Theta$ that is integrable with respect to $\pi$. For $b \in [0,1]$ define the normalizing constant $Z_b$ and the **power posterior** $p_b$ by

$$Z_b = \int_\Theta L(\theta)^b\,d\pi(\theta), \qquad dp_b(\theta) = \frac{L(\theta)^b}{Z_b}\,d\pi(\theta).$$

Here $0^0=1$, a quotient by zero is zero (so $p_b$ is the zero measure if $Z_b=0$), and a nonintegrable function has integral zero. The marginal likelihood is $Z_1$.

Fix a real sequence $(\beta_k)_{k\ge 0}$ and a natural number $K$ with $0=\beta_0\le\beta_1\le\cdots\le\beta_K=1$. This includes strictly increasing schedules and allows repeated temperatures.

1. We have $Z_0=1$, and for each $0\le k<K$ the ratio of consecutive normalizing constants is an integral against the earlier power posterior. The ratios multiply to the marginal likelihood:

    $$\frac{Z_{\beta_{k+1}}}{Z_{\beta_k}} = \int_\Theta L(\theta)^{\beta_{k+1}-\beta_k}\,dp_{\beta_k}(\theta), \qquad Z_1 = \prod_{k=0}^{K-1}\frac{Z_{\beta_{k+1}}}{Z_{\beta_k}}.$$

2. Let $(\Omega,\mu)$ be a probability space with $\Omega$ in the same universe as $\Theta$. Take a positive integer $n$ and measurable maps $X_{k,m}:\Omega\to\Theta$ indexed by nonnegative integers. For $k<K$ and $m<n$, suppose $X_{k,m}$ has law $p_{\beta_k}$ and the blocks $(X_{k,m})_{m<n}$ are independent across $k<K$. Independence within a block is not required. Then the **stepping-stone estimator** is unbiased:

    $$\widehat Z_1(\omega) = \prod_{k=0}^{K-1}\frac{1}{n}\sum_{m=0}^{n-1} L(X_{k,m}(\omega))^{\beta_{k+1}-\beta_k}, \qquad \int_\Omega \widehat Z_1\,d\mu = Z_1.$$

3. **Path sampling.** If $L>0$ almost everywhere under $\pi$ and $b\mapsto\int_\Theta |\ln L(\theta)|\,dp_b(\theta)$ is integrable on $[0,1]$, then, with $\ln 0$ assigned the value zero,

    $$\ln Z_1 = \int_0^1 \left(\int_\Theta \ln L(\theta)\,dp_b(\theta)\right) db.$$

## Sources

- M. A. Suchard, P. Lemey, G. Baele, D. L. Ayres, A. J. Drummond and A. Rambaut, "Bayesian phylogenetic and phylodynamic data integration using BEAST 1.10", Virus Evolution 4 (2018) vey016, Section 3 ("Flexible model design", marginal likelihood estimation by path sampling, stepping-stone and generalized stepping-stone sampling), <https://doi.org/10.1093/ve/vey016>, PMCID PMC6007674.
- W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, "Improving marginal likelihood estimation for Bayesian phylogenetic model selection", Systematic Biology 60 (2011) 150–160, Methods, "Steppingstone Sampling" (the power posterior, the product of the $K$ ratios, their importance-sampling estimates and the unbiasedness of the estimate) and "A Better Path", and Marginal Likelihood Estimation, "Thermodynamic Integration", <https://doi.org/10.1093/sysbio/syq085>.
