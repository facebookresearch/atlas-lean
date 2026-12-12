# REML heritability under a misspecified high-dimensional mixed model

If only a random subset of SNPs has effects but the fitted mixed model gives every SNP a random effect, REML still estimates the error variance and the total genetic variance consistently in the proportional high-dimensional regime, so heritability is consistent.

Let $y=X\beta+e$ with $X$, $\beta$ and $e$ mutually independent, $X$ an $n\times p$ matrix of independent $N(0,1)$ entries, a random fraction $\omega\in(0,1]$ of the coordinates of $\beta$ independent $N(0,\sigma_g^2/(\omega p))$ and the rest zero, $e\sim N(0,\sigma_e^2I_n)$, $\sigma_e^2>0$, $\sigma_g^2>0$, $n,p\to\infty$ with $n/p\to\tau\in(0,\infty)$, and fit by REML the working model $y=X\gamma+e$ with $\gamma\sim N(0,(\sigma_\gamma^2/p)I_p)$.

**Theorem (Jiang, Li, Paul, Yang and Zhao, 2016).** Under the hypotheses above

$$
\hat\sigma_e^2\xrightarrow{\ \mathbb{P}\ }\sigma_e^2,\qquad \hat\sigma_\gamma^2\xrightarrow{\ \mathbb{P}\ }\sigma_g^2,\qquad \hat h^2=\frac{\hat\sigma_\gamma^2}{\hat\sigma_\gamma^2+\hat\sigma_e^2}\xrightarrow{\ \mathbb{P}\ }\frac{\sigma_g^2}{\sigma_g^2+\sigma_e^2},
$$

so the working per-SNP variance $\hat\sigma_\gamma^2/p$ estimates the average effect variance $\sigma_g^2/p$ rather than the variance $\sigma_g^2/(\omega p)$ of a nonzero effect. The Gaussian design is a special case of the source's design conditions; its central limit theorem is not restated here.

## Depends on

None.

## Proof depends on

- [Spectral REML criterion for GREML variance components](../../greml-and-haseman-elston-estimation-of-snp-herit/spectral-log-lik.md)
- [Marchenko–Pastur theorem for sample covariance matrices](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sparse true model and dense working LMM.
2. Marchenko-Pastur analysis of the REML equations.
3. Consistency of heritability and its asymptotic variance.

## Sources

- [J. Jiang, C. Li, D. Paul, C. Yang and H. Zhao, *On high-dimensional misspecified mixed model analysis in genome-wide association study*, Annals of Statistics 44 (2016), 2127-2160](https://doi.org/10.1214/15-AOS1421)
