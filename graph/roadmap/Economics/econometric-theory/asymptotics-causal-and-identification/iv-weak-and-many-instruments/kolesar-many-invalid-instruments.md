# Identification and inference with many invalid instruments

When many instruments also affect the outcome directly but those direct effects are orthogonal to the first-stage effects, the structural coefficient remains identified, and LIML-type and bias-corrected 2SLS estimators are consistent and asymptotically normal under many-instrument asymptotics.

**Setting.** Consider $y=X\beta+Z\gamma+\varepsilon$ and $X=Z\pi+v$ with scalar endogenous $X$, $Z\in\mathbb R^{n\times K}$ nonstochastic of full column rank, exogenous covariates partialled out, and direct effects $\gamma$ of the instruments on the outcome. Errors $(\varepsilon_i,v_i)$ are i.i.d. with mean zero, finite fourth moments and positive definite covariance. Assume $K/n\to\alpha\in[0,1)$, $\pi'Z'Z\pi/n\to\Phi>0$, $\gamma'Z'Z\gamma/n\to\Phi_\gamma$, and the orthogonality condition

$$
\frac1n\pi'Z'Z\gamma\to0 .
$$

**Theorem (Kolesár, Chetty, Friedman, Glaeser and Imbens 2015).** Under limiting orthogonality, $\beta$ is the limit of the coefficients from projecting $Z(\pi\beta+\gamma)$ on $Z\pi$. With proportional growth and endogeneity, ordinary two-stage least squares is inconsistent; LIML is also generally inconsistent when the direct effects do not vanish. The modified bias-corrected two-stage least-squares estimator is consistent. Under the additional assumptions in Theorem 2 of Kolesár et al., including strictly positive limiting instrument share and signal cross-product $\pi'Z'Z\gamma=o(\sqrt n)$ in the no-controls setup, that estimator is asymptotically normal about $\beta$ with an additional variance contribution from the direct effects.

## Expansion

- Use the orthogonality condition to show that the reduced-form and first-stage signals identify $\beta$ despite nonzero $\gamma$.
- Express each estimator as a ratio of quadratic forms in $y$ and $X$ with weights built from $P_Z$ and $M_Z$.
- Show that the direct effects enter the numerators only through $\pi'Z'Z\gamma/n$, which vanishes, and through a variance term proportional to $\Phi_\gamma$.
- Apply central limit theorems for quadratic forms under many-instrument asymptotics to obtain normality and the variance formula.

## Depends on

- [Many-instrument and many-weak-instrument asymptotic sequences](many-instrument-asymptotic-sequence.md)

## Proof depends on

- [Bekker many-instrument asymptotics: 2SLS inconsistent, LIML consistent](bekker-many-instrument-asymptotics.md)

## Sources

- M. Kolesar, R. Chetty, J. Friedman, E. Glaeser, G. W. Imbens (2015). [Identification and Inference With Many Invalid Instruments](https://doi.org/10.1080/07350015.2014.978175). *Journal of Business & Economic Statistics* 33, 474-484.
