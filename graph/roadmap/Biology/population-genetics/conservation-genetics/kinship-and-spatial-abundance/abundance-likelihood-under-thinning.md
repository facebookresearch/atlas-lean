# Density likelihood after spatial thinning

On a finite-area state region, let the activity centres form a homogeneous [Poisson point process](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md) of density $D\ge0$. Given the centres, individuals are detected independently, with each centre $x$ retained with the fixed probability $p_\bullet(x;\theta)$. Suppose the [effective sampling area](effective-sampling-area.md) $a(\theta)$ is positive. The marginal law of the number $n$ of distinct detected individuals is Poisson with mean $D\,a(\theta)$. With $\theta$ fixed, its likelihood as a function of $D$ is maximized at

$$\widehat D=\frac{n}{a(\theta)}.$$

Independent thinning gives the Poisson mean. For $n>0$ the log likelihood on $D>0$ differs from $n\log D-Da(\theta)$ only by a constant; its derivative vanishes at the displayed value and its second derivative is negative. For $n=0$ the likelihood decreases on $[0,\infty)$ and its maximum is at zero. If $a(\theta)=0$, a zero count supplies no information about $D$; that case is excluded. The formula conditions on the detection parameters and does not claim that $\theta$ can be estimated from the count alone.

## Depends on

- [Poisson point process with finite intensity](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Effective sampling area](effective-sampling-area.md)

## Proof depends on

- [Poisson point process with finite intensity](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)

## Sources

- D. L. Borchers and M. G. Efford, “Spatially Explicit Maximum Likelihood Methods for Capture–Recapture Studies,” *Biometrics* 64 (2008), 377–385, §§3.1–3.2, equations (1)–(2), spatial Poisson likelihood and its homogeneous-density factorization. [Journal article](https://doi.org/10.1111/j.1541-0420.2007.00927.x).
