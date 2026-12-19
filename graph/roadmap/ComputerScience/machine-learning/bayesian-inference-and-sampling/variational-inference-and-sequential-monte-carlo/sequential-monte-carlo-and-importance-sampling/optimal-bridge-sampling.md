# Meng-Wong optimal bridge sampling for ratios of normalizing constants

The ratio of two normalizing constants can be estimated through any bridge function using samples from both distributions, and when the two densities overlap a specific bridge minimizes the asymptotic relative variance of the resulting estimator.

**Theorem (Meng–Wong).** Let $q_1,q_2$ be nonnegative unnormalized densities with normalizers $c_1,c_2\in(0,\infty)$, normalized densities $p_i=q_i/c_i$, and $r=c_1/c_2$. For any bridge function $\alpha$ with $0<|\int\alpha\,q_1q_2|<\infty$,

$$
r=\frac{E_{p_2}[q_1\alpha]}{E_{p_1}[q_2\alpha]} .
$$

Take independent i.i.d. samples of sizes $n_1,n_2$ from $p_1,p_2$ with $n=n_1+n_2\to\infty$ and $n_i/n\to s_i\in(0,1)$, and let $\hat r_\alpha$ be the ratio of the sample average of $q_1\alpha$ over the $p_2$-sample to that of $q_2\alpha$ over the $p_1$-sample, with $\hat r_\alpha=0$ when the denominator average is zero; since that average converges almost surely to $E_{p_1}[q_2\alpha]=c_1^{-1}\int\alpha q_1q_2\ne0$, this convention applies with probability tending to zero. If $E_{p_1}[(q_2\alpha)^2]<\infty$ and $E_{p_2}[(q_1\alpha)^2]<\infty$, then $\sqrt n(\hat r_\alpha-r)/r\Rightarrow N(0,\mathrm{AV}(\alpha))$ with

$$
\mathrm{AV}(\alpha)=\frac{\mathrm{Var}_{p_1}(q_2\alpha)}{s_1(E_{p_1}q_2\alpha)^2}+\frac{\mathrm{Var}_{p_2}(q_1\alpha)}{s_2(E_{p_2}q_1\alpha)^2}.
$$

Assume positive overlap, $H=\int\frac{p_1p_2}{s_1p_1+s_2p_2}>0$. Then over all such bridges $\mathrm{AV}$ is minimized by $\alpha_{\mathrm{opt}}\propto1/(s_1q_1+s_2\,r\,q_2)$, with minimal value

$$
\mathrm{AV}(\alpha_{\mathrm{opt}})=\frac1{s_1s_2}\Bigl(\frac1H-1\Bigr).
$$

The theorem concerns the asymptotic variance, not the finite-sample mean squared error, which can be infinite: for $p_1=p_2$ uniform on $(0,1)$ and $\alpha(x)=e^{-1/x}$ both second moments are finite but the denominator average can be arbitrarily small with positive probability. The bracket is nonnegative: with $w=s_1p_1+s_2p_2$ and $f_i=p_i/w$, $s_1f_1+s_2f_2=1$ and $E_wf_i=1$, so $H=E_w[f_1f_2]=(1-s_1E_wf_1^2)/s_2\le1$ by Jensen's inequality, with equality if and only if $p_1=p_2$, where the optimal bridge estimates $r$ exactly. Because $\alpha_{\mathrm{opt}}$ involves $r$, it is used through the fixed-point iteration $r^{(t+1)}=\hat r_{\alpha(r^{(t)})}$, which for samples with $q_1,q_2>0$ at the sample points has a unique positive fixed point, the root of a strictly monotone score equation.

## Expansion

Verify the identity by writing both expectations as $\int\alpha q_1q_2$ divided by $c_2$ and $c_1$. Derive the asymptotic distribution of $\hat r_\alpha$ by the central limit theorem for the two independent sample means and the delta method for their ratio, which gives $\mathrm{AV}(\alpha)$. Minimize $\mathrm{AV}$ over $\alpha$ by the Cauchy–Schwarz inequality, which yields $\alpha_{\mathrm{opt}}$ and its minimal value, and compare with the importance-sampling special cases $\alpha=1/q_2$ and $\alpha=1/q_1$. Prove existence and uniqueness of the fixed point of the iteration by monotonicity of the score equation in $r$.

## Depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Proof depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)
- [Integrals against a power posterior](../../marginal-likelihood-estimation/integral-power-posterior.md)

## Sources

- X.-L. Meng and W. H. Wong, *Simulating ratios of normalizing constants via a simple identity: a theoretical exploration*, Statistica Sinica 6(4) (1996), 831–860, Section 3, [https://www3.stat.sinica.edu.tw/statistica/j6n4/j6n43/j6n43.htm](https://www3.stat.sinica.edu.tw/statistica/j6n4/j6n43/j6n43.htm).
- A. Gelman and X.-L. Meng, *Simulating normalizing constants: from importance sampling to bridge sampling to path sampling*, Statistical Science 13(2) (1998), 163–185, <https://doi.org/10.1214/ss/1028905934>.
