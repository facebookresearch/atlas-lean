# Spatial covariance and admissible semivariograms

A covariance model must give nonnegative variances to all linear combinations of site values. A semivariogram is tested differently: only contrasts, whose coefficients sum to zero, enter its sign condition.

For a real field with finite second moments, write $C(s,t)=\operatorname{Cov}(Z(s),Z(t))$. A covariance kernel is symmetric and gives a positive semidefinite matrix on **every** finite list of sites: $\sum_{ij}a_i a_j C(s_i,s_j)\geq0$ for every real vector $a$. Under second-order stationarity the mean is constant and $C(s,s+h)=C(h)$ depends only on the lag vector. Dependence only on its length requires the additional assumption of isotropy.

For a real field on $\mathbb R^d$ whose increments are square-integrable, have zero mean and have variance depending only on lag, define the **semivariogram** by $\gamma(h)=\tfrac12\operatorname{Var}(Z(s+h)-Z(s))$. The full variogram in this convention is $2\gamma$. An admissible semivariogram has $\gamma(0)=0$, is even, and satisfies

$$
\sum_{i,j}a_i a_j\,\gamma(s_i-s_j)\leq0
\qquad\text{whenever }\sum_i a_i=0
$$

for every finite set of sites and real coefficients. These conditions characterize scalar semivariograms on $\mathbb R^d$. Under second-order stationarity, expanding the increment gives $\gamma(h)=C(0)-C(h)$; lag-dependent increment variance alone does not provide a stationary covariance for the levels.

## Why the sign matters

With second-order stationarity the $C(0)$ terms vanish on a zero-sum contrast. The remaining sum is minus the variance of $\sum_i a_i Z(s_i)$. Nonnegative ordinates are not enough: try $\gamma(h)=|h|^4$ at $0,1,2$ on the line with coefficients $(1,-2,1)$. The contrast sum is $2(-2+16-2)=24>0$, so the curve cannot serve as a semivariogram.

## What sampling geometry lets you estimate

For observations $z_i$ on comparable supports, let $P$ be the nonempty set of unordered site pairs in a chosen lag bin (including its opposite direction). The bin estimate is $\widehat\gamma(P)=(2|P|)^{-1}\sum_{(i,j)\in P}(z_i-z_j)^2$. Do not assign zero to an empty bin. Wider distance or angle tolerances add pairs at the cost of mixing lags. Pairs sharing a site need not be independent replicates.

At $(0,0),(1,0),(0,1)$ take values $2,4,8$. At unit lag the horizontal bin gives $2$ and the vertical bin gives $18$, one pair each. Pooling those two pairs gives $10$. The difference is worth investigating; one pair in each direction does not establish anisotropy. A fitted curve must still pass admissibility, and its suitability for this field is an empirical question.

## Depends on

- [Covariance matrix of a random vector](../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Positive-definite kernel](../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)

## Proof depends on

- [The covariance matrix is positive semidefinite](../../../Probability/moments/variances-and-covariances/covariance-matrices/pos-semidef-covariance-matrix.md)

## Sources

- C. E. Rasmussen and C. K. I. Williams, [*Gaussian Processes for Machine Learning*, chapter 4](https://gaussianprocess.org/gpml/chapters/RW4.pdf), §4.1 “Preliminaries,” pp. 79–80: weak stationarity (footnote 2), isotropy, and positive semidefinite Gram matrices. These covariance conditions do not require Gaussian observations.
- C. Dörr and M. Schlather, [*Characterization theorems for pseudo cross-variograms*](https://doi.org/10.1017/jpr.2022.133), [open author version](https://arxiv.org/pdf/2112.02595v1), §1 and the opening paragraph of §2 (the scalar criterion, not the multivariate extension).
- Duke STA 444, [Lecture 13, “Empirical Semivariogram”](https://www2.stat.duke.edu/~cr173/Sta444_Fa18/slides/Lec13/Lec13.Rmd), and [*Experimental Variogram Tolerance Parameters*](https://geostatisticslessons.com/lessons/variogramparameters), “Choice of Directions,” “Choice of Lag Spacing” and “Lag Tolerance.”
