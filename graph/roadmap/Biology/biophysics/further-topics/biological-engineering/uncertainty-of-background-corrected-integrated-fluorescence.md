# Uncertainty from a finite fluorescence background estimate

Subtracting a shared noisy estimate of background from every pixel of a bead image does not create independent errors at those pixels. Its contribution to the variance of the integrated reading scales with the square of the object-region size.

Take the background-corrected integrated estimate $\widehat F$ with fixed disjoint object and background masks of sizes $n,m\ge1$. Assume that all $n+m$ pixel intensities have finite second moments and are pairwise uncorrelated across distinct pixels. Object pixel $i$ has variance $v_i\ge0$; each background pixel has variance $v_B\ge0$. Then

$$
\operatorname{Var}(\widehat F)=\sum_{i\in R} v_i+\frac{n^2}{m}v_B.
$$

**Derivation.** The coefficient of an object pixel is $1$ and that of a background pixel is $-n/m$. All off-diagonal covariances in the variance of this linear combination vanish. The $m$ background pixels thus contribute $m(n/m)^2v_B$. The minus sign removes background from the *mean*, not from its uncertainty.

For $n=2,m=4$ with unit variance at every pixel, the variance is $2+4/4=3$. Treating two uses of a single estimated background mean as independent would instead give $2+2/4=2.5$. With $n$ and all variances held fixed, the background term tends to zero as $m$ increases; it is already zero when $v_B=0$. Nonzero pixel covariances require keeping their weighted terms, and data-dependent masks require a different calculation. A precise estimate may still be biased if the background in the two regions differs.

## Depends on

- [Background-corrected integrated fluorescence](background-corrected-integrated-bead-fluorescence.md)

## Proof depends on

- [Background-corrected integrated fluorescence](background-corrected-integrated-bead-fluorescence.md)
- [Variance of a linear combination of inputs](../../../../Physics/quantities-and-measurement/propagation-of-measurement-uncertainty/measurement-function-variance-linear-com.md)

## Sources

- J. C. Waters, [“Accuracy and precision in quantitative fluorescence microscopy”](https://doi.org/10.1083/jcb.200903097), *Journal of Cell Biology* (2009), “Background fluorescence reduces dynamic range and decreases SNR,” for the weighted intensity estimator.
- P. Bankhead, [“Noise,” *Introduction to Bioimage Analysis*](https://bioimagebook.github.io/chapters/3-fluorescence/3-formation_noise/formation_noise.html), “Background” and “Adding & averaging noisy images,” for adding independent variances and scaling a noise term. The expression here applies the covariance identity to the estimator's weights; zero covariance, rather than independence, suffices.
