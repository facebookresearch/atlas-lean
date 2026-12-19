# Effective sampling area under spatially varying detection

Let $S\subseteq\mathbb R^2$ be a measurable survey region with finite positive area. For fixed detection parameters $\theta$, let $p_\bullet(x;\theta)\in[0,1]$ be the measurable probability that an individual with activity centre $x\in S$ is detected **at least once** over the entire survey. Define its effective sampling area by

$$a(\theta)=\int_S p_\bullet(x;\theta)\,dx.$$

It lies between zero and the area of $S$. At constant population density $D$, the expected number of distinct detections is $D\,a(\theta)$ under independent detection of centres. Thus a perfectly detecting survey of an area $a(\theta)$ has the same expected count as the actual survey. This is not the sum of the physical areas of detection devices; overlaps and repeated occasions enter through the probability of at least one detection.

## Sources

- D. L. Borchers and M. G. Efford, “Spatially Explicit Maximum Likelihood Methods for Capture–Recapture Studies,” *Biometrics* 64 (2008), 377–385, §§3.1–3.2, equation (2) and the effective-sampling-area interpretation. The finite-area case is stated here. [Journal article](https://doi.org/10.1111/j.1541-0420.2007.00927.x).
