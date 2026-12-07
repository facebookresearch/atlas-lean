# Discrete-metric dCov null law for SNP genotypes

This page concerns the large-sample distribution, under independence, of the empirical distance covariance between two SNP genotypes when the genotype space $\{0,1,2\}$ carries the discrete metric. This law is what gives p-values for a test of SNP–SNP dependence without permutations.

**Setting.** Each single-nucleotide polymorphism (SNP) has genotype space $\{0,1,2\}$ (number of minor alleles). Nothing guarantees that two minor alleles act twice as strongly as one (heterozygote effects exist), so one may use the **discrete metric** $d(0,1) = d(1,2) = d(0,2) = 1$, which assumes no genetic model. Every three-point metric space has strong negative type, so the distance covariance $\mathrm{dCov}(X,Y)$ vanishes iff $X$ and $Y$ are independent. For a sample $(X_k,Y_k)_{k\le n}$ of size $n$, its empirical version is $\widehat{\mathrm{dCov}}^2(X,Y) = n^{-2}\sum_{i,j=1}^{n}\tilde D^X_{ij}\tilde D^Y_{ij}$, where $\tilde D$ is the doubly centered within-sample distance matrix: $\tilde D^X_{ij} = d(X_i,X_j) - \frac{1}{n}\sum_{k=1}^{n} d(X_i,X_k) - \frac{1}{n}\sum_{k=1}^{n} d(X_k,X_j) + \frac{1}{n^2}\sum_{k,l=1}^{n} d(X_k,X_l)$, and $\tilde D^Y_{ij}$ is the same with $Y$ in place of $X$.

**Notation.** Write $p_0 = \Pr(X=0)$, $p_1 = \Pr(X=1)$, $p_2 = \Pr(X=2)$ and $q_0 = \Pr(Y=0)$, $q_1 = \Pr(Y=1)$, $q_2 = \Pr(Y=2)$, so that $p_j = \Pr(X=j)$ and $q_j = \Pr(Y=j)$ for $j \in \{0,1,2\}$. The sums are over $j \in \{0,1,2\}$, so $\sum_j p_j^2 = p_0^2 + p_1^2 + p_2^2$ and $\sum_j q_j^2 = q_0^2 + q_1^2 + q_2^2$. The numbers $\lambda_1$ and $\lambda_2$, written $\lambda_a$ for $a \in \{1,2\}$, are the two nonzero eigenvalues of the centered distance operator of $X$. They are given by the formula for $\lambda_{1,2}$ in the theorem below, where $\lambda_1$ takes the plus sign and $\lambda_2$ takes the minus sign. The numbers $\mu_1$ and $\mu_2$, written $\mu_b$ for $b \in \{1,2\}$, are the same for $Y$, given by the formula for $\mu_{1,2}$ below, where $\mu_1$ takes the plus sign and $\mu_2$ takes the minus sign. The four variables $Z_{ab}^2$, for $a,b \in \{1,2\}$, are independent chi-squared variables with one degree of freedom ($\chi^2_1$), that is, squares of independent standard normal variables. The arrow $\xrightarrow{d}$ denotes convergence in distribution.

**Theorem.** Let $(X_k,Y_k)_{k\le n}$ be i.i.d. pairs of genotypes in $\{0,1,2\}^2$ with marginal probabilities $p_j = \Pr(X = j)$ and $q_j = \Pr(Y = j)$, and let $\widehat{\mathrm{dCov}}^2$ be computed with the discrete metric. If $X$ and $Y$ are independent then, as $n \to \infty$,
$$ n\,\widehat{\mathrm{dCov}}^2(X,Y) \xrightarrow{d} \sum_{a,b\in\{1,2\}}\lambda_a\mu_b\,Z_{ab}^2, \qquad Z_{ab}^2 \overset{\text{iid}}{\sim} \chi^2_1, $$
with the following eigenvalues: discrete metric: $\lambda_{1,2} = \dfrac{1 - \sum_j p_j^2}{2} \pm \sqrt{\dfrac{(1 - \sum_j p_j^2)^2}{4} - 3\,p_0p_1p_2}$, and $\mu_{1,2}$ the same expression in $q$, that is, $\mu_{1,2} = \dfrac{1 - \sum_j q_j^2}{2} \pm \sqrt{\dfrac{(1 - \sum_j q_j^2)^2}{4} - 3\,q_0q_1q_2}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Distance covariance is a degenerate V-statistic. Under independence its kernel factorizes into the doubly centered distance kernels of $X$ and $Y$, so $n\widehat{\mathrm{dCov}}^2$ converges to $\sum\lambda_a\mu_b Z_{ab}^2$, where $\lambda_a$ and $\mu_b$ are the eigenvalues of the centered distance operators. On a three-point space these operators are $3\times 3$ matrices of rank at most $2$, and their nonzero eigenvalues are the roots of $\lambda^2 - (1 - \sum_j p_j^2)\lambda + 3p_0p_1p_2$ (discrete metric), so they sum to $1 - \sum_j p_j^2$ and multiply to $3p_0p_1p_2$. This gives the closed forms above.

## Sources

- Fernando Castro-Prado, Javier Costas, Dominic Edelmann, Wenceslao González-Manteiga and David R. Penas, "Testing for genetic interactions in complex disease with distance correlation", *Biometrical Journal* 68(5) (2026), e70150, <https://doi.org/10.1002/bimj.70150>; arXiv:2012.05285v3, Theorem 3.1 (Section 3.2; proof in Supporting Information Appendix B, via Lemma B.1, after Edelmann and Goeman), <https://doi.org/10.48550/arXiv.2012.05285>.
