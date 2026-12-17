# Beta-mixture marginals for every mutation Wright-Fisher solution

Let $\theta_1,\theta_2>0$, $\theta=\theta_1+\theta_2$, and let $X$ solve
the [selection-mutation martingale problem](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
with $\alpha=0$ and $X_0=x\in[0,1]$ almost surely.
Let $q_n^\theta(t)$ be the [entrance probabilities of the pure-death line count](transition-probabilities-q-theta-n-t-of-the-non.md)
with rates $\lambda_n=n(n+\theta-1)/2$. For every $t>0$,

$$\mathcal L(X_t)=K_t(x,\cdot):=
 \sum_{n=0}^\infty q_n^\theta(t)
 \sum_{l=0}^n\binom nl x^l(1-x)^{n-l}
 \operatorname{Beta}(\theta_1+l,\theta_2+n-l).$$

Use the usual binomial endpoint conventions, including $0^0=1$.
The positive parameters make every Beta law a probability measure on
$[0,1]$; the displayed mixture is a probability measure. At time zero set
$K_0(x,\cdot)=\delta_x$ rather than using a finite-state entrance distribution.
The formula identifies the marginal of any solution; it does not assume or
prove existence of the canonical continuous-path process.

The kernels $K_t$ preserve $\operatorname{Beta}(\theta_1,\theta_2)$ and
converge to it in total variation uniformly in $x$. More precisely, for
$d_{\rm TV}(\mu,\nu)=\sup_A|\mu(A)-\nu(A)|$,

$$d_{\rm TV}(K_t(x,\cdot),\operatorname{Beta}(\theta_1,\theta_2))
 \le1-q_0^\theta(t)\longrightarrow0.$$

## Depends on


- [Martingale problem with selection and mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Pure-death entrance probabilities](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Fixed-count binomial–Beta kernel](fixed-count-binomial-beta-kernel.md)

## Proof depends on


- [Pure-death entrance probabilities](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Killed moment duality and its finite moment equations](../../wright-fisher-diffusion-with-mutation/moment-duality-with-mutation-killed-absorbed-blo.md)
- [Compactly supported measures are determined by their moments](../../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md)
- [Mixed moments of the beta law](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-pow-mul-one-sub-pow-beta-measur.md)
- [Beta-function ratio as rising factorials](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-add-nat-div-beta.md)

## Expansion

Let $K^{(n)}=K_{\theta_1,\theta_2}^{(n)}$ be the [fixed-count kernel](fixed-count-binomial-beta-kernel.md). Applying the [Beta moment formula](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-pow-mul-one-sub-pow-beta-measur.md) (its case $m=0$) and the [rising-factorial form of the Beta-function ratio](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-add-nat-div-beta.md) to its components gives

$$g_{n,k}(x):=\int y^k K^{(n)}(x,dy)=\sum_{l=0}^n\binom nl x^l(1-x)^{n-l}\frac{(\theta_1+l)_{(k)}}{(\theta+n)_{(k)}}.$$

- **Finite generator identity.** With $a_k=k(k-1+\theta_1)/2$, establish $\lambda_n(g_{n-1,k}-g_{n,k})=a_kg_{n,k-1}-\lambda_kg_{n,k}$ for $n,k\ge1$. At index $l$ in the degree-$n$ Bernstein basis, the coefficient on the left is $\frac{k}{2}\big[n(\theta_1+l)_{(k)}/(\theta+n)_{(k)}-l(\theta_1+l)_{(k-1)}/(\theta+n)_{(k-1)}\big]$. Match it to the right by the rising-factorial recurrence, and verify separately that the right side vanishes for $n=0$. This relates the two generators on the mixture moments; it does not identify the line count with the killed moment dual.
- **Uniform moment limit.** For $L\sim\operatorname{Bin}(n,x)$ and $Y\mid L\sim\operatorname{Beta}(\theta_1+L,\theta_2+n-L)$, verify that $\mathbb E[Y]-x=(\theta_1-\theta x)/(\theta+n)$ and $\operatorname{Var}(Y)\le 1/[4(\theta+n+1)]+n/[4(\theta+n)^2]$. Use Cauchy–Schwarz and $|Y^k-x^k|\le k|Y-x|$ to obtain $g_{n,k}(x)\to x^k$ uniformly for each fixed $k\ge1$; $g_{n,0}=1$.
- **Entrance-chain moment equations.** Apply Dynkin's identity to the bounded function $n\mapsto g_{n,k}(x)$ from time $\varepsilon>0$, using the finite identity to bound its generator uniformly in $n$. As $\varepsilon\downarrow0$, use bounded convergence, the uniform moment limit, and $B_\varepsilon\to\infty$ for the entrance count $B$. Obtain the integral form of $u_k'=a_ku_{k-1}-\lambda_ku_k$ for $u_k(t)=\sum_n q_n^\theta(t)g_{n,k}(x)$, with $u_0=1$ and $u_k(0)=x^k$, without differentiating or rearranging the alternating entrance series at zero.
- **Identification for every solution.** Match the entrance-mixture equations to the solution's moment equations. Use uniqueness of each finite triangular system, then moment determinacy on $[0,1]$, to identify the marginal law.
- **Invariance.** Show that every fixed-count kernel preserves the Beta prior: integrate the binomial likelihood under the prior to get the beta-binomial predictive weights, then mix the corresponding Beta posteriors with those weights to recover the prior. This gives invariance of the full mixture as well.
- **Total variation.** Use the zero-count component, which is the prior itself, to bound total variation by $1-q_0^\theta(t)$. Establish that the entrance count reaches zero in finite time almost surely to obtain the uniform limit.

## Sources

- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electronic Journal of Statistics 10 (2016), 3452–3489, <https://doi.org/10.1214/16-EJS1194>, preprint <https://arxiv.org/abs/1607.02896>, Section 2.1.2, equation (11) and the death-process definition before it. The displayed mixture is the two-type projection; the source attributes the transition representation to Ethier and Griffiths (1993).
- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, Section 5.2 and Section 7.5, (7.21)–(7.23), for the corresponding one-way case. The argument for every solution and the precise convergence bound are supplied above.
