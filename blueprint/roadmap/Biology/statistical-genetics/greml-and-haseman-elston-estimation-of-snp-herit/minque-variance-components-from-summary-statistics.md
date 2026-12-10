# MINQUE variance components from summary statistics

Let $n>1$ and, for categories $i=1,\dots,k$, let $X_i$ be an $n\times p_i$ matrix with $p_i>0$ centred columns $x_l$ ($l\in\mathcal C_i$, $\sum_a x_{la}=0$). Write $K_i=X_iX_i^{\top}/p_i$, $M=I_n-n^{-1}\mathbf 1_n\mathbf 1_n^{\top}$, and, for matrices $A_1,\dots,A_k$ and $y\in\mathbb R^n$, $q_i=y^{\top}A_iy$, $S_{ij}=\operatorname{tr}(A_iK_j)$ and $\hat\sigma=S^{-1}q$, where $S^{-1}$ is taken to be $0$ when $S$ is singular. Write $s_y^2=y^{\top}y/(n-1)$ and $\hat z_l=x_l^{\top}y/(\sqrt n\,s_y)$ for the marginal score of column $l$.

**Moment equations.** Let $y$ be a random vector in $\mathbb R^n$ whose entries are square integrable, with $\mathbb E[y]=0$ and $\mathbb E[y_ay_b]=\big(\sum_{i=1}^k\sigma_iK_i+\sigma_eM\big)_{ab}$ for some variances $\sigma_1,\dots,\sigma_k\ge0$ and $\sigma_e\ge0$. For symmetric $A_1,\dots,A_k$ with $\operatorname{tr}(A_iM)=0$, each $q_i$ is integrable with

$$\mathbb E[q_i]=\sum_{j=1}^k\sigma_jS_{ij},$$

and, if $S$ is invertible, each $\hat\sigma_i$ is integrable with $\mathbb E[\hat\sigma_i]=\sigma_i$.

**Weighted SNP forms.** Suppose $x_l^{\top}x_l=n$ for every column, and let $w_l\ge0$ be weights. Put

$$A_i=\frac1{p_i}\sum_{l\in\mathcal C_i}w_l\,x_lx_l^{\top}-c_iM,\qquad c_i=\frac{n}{(n-1)\,p_i}\sum_{l\in\mathcal C_i}w_l .$$

Then each $A_i$ is symmetric with $\operatorname{tr}(A_iM)=0$, and

$$S_{ij}=\frac{n^2}{p_ip_j}\sum_{l\in\mathcal C_i}w_l\sum_{t\in\mathcal C_j}\Big(\frac{x_l^{\top}x_t}{n}\Big)^2-c_i\,n .$$

For every $y$ with $My=y$ and $s_y^2>0$,

$$q_i=\frac{n\,s_y^2}{p_i}\sum_{l\in\mathcal C_i}w_l\big(\hat z_l^2-1\big),$$

and $\hat\sigma=S^{-1}q$ with these $q_i$.

**Not every form is a function of the scores.** Let $u,v\in\mathbb R^n$ satisfy $Mu=u$, $Mv=v$, $u^{\top}u=v^{\top}v=1$ and $u^{\top}v=0$, and let $A=uu^{\top}-vv^{\top}+uv^{\top}+vu^{\top}$. Then $A$ is symmetric with $\operatorname{tr}(AM)=0$; $u^{\top}(u+v)=u^{\top}(u-v)$ and $\lVert u+v\rVert^2=\lVert u-v\rVert^2=2$; for the single column $\sqrt n\,u$, the phenotypes $u+v$ and $u-v$ have the same marginal score; $(u+v)^{\top}A(u+v)=2$ and $(u-v)^{\top}A(u-v)=-2$; and there is no function $f$ with $y^{\top}Ay=f(u^{\top}y,\,y^{\top}y)$ for every $y$ with $My=y$.

## Remarks

**The source's claims beyond the statement above.** Zhou (2017), Section 2: "Our method applies to the following LMMs that can be used to partition SNP heritability into $k$ different nonoverlapping categories: (2.1) $y=\sum_{i=1}^k g_i+\varepsilon$, $g_i\sim\mathrm{MVN}(0,\sigma_i^2K_i)$, $\varepsilon\sim\mathrm{MVN}(0,\sigma_{k+1}^2M)$". "We also define the scaled version of the variance components as $h^2=(h_1^2,\dots,h_k^2)=(\sigma_1^2/s_y^2,\dots,\sigma_k^2/s_y^2)=\sigma^2/s_y^2$". "Importantly, computation of $S$ only requires knowing the average relatedness in the data instead of the detailed pairwise relatedness values. Therefore, as we will show below, $S$ can also be estimated using the genetic relatedness matrices for a subset of individuals or for individuals from a reference panel." "MQS-HEW is mathematically equivalent to the renowned Haseman–Elston (HE) cross-product regression". "For $k = 1$, MQS-LDW is equivalent to a special form of LDSC [...] that sets the intercept to be exactly one and that effectively computes LD scores using all SNPs genome-wide." "One key feature of MQS is that we can use a random subset of individuals to obtain an estimate of $S$ without reducing much of the statistical efficiency of the variance component estimates $\sigma^2$ with respect to MQS estimation using the full data."

## Sources

- X. Zhou, "A unified framework for variance component estimation with summary statistics in genome-wide association studies", Ann. Appl. Stat. 11 (2017), Section 1 and Section 2 (model (2.1), the estimator $\hat\sigma^2=S^{-1}q$ its HE and LDSC special cases, and the prespecified SNP weights shared by $q$ and $S$), <https://doi.org/10.1214/17-aoas1052>, PMCID PMC5836736.
