# Chamberlain zero information under a conditional median restriction

In binary response with only a conditional median restriction on the latent error, the semiparametric information for the index coefficients is zero, so no regular root-n consistent estimator of them exists.

**Setting.** Consider $Y=\mathbf{1}\{X^\top\beta+U>0\}$ with $\beta$ scale-normalized, $X$ containing a continuously distributed component with nonzero coefficient, and the model consisting of all conditional laws of $U$ given $X$ with $\operatorname{Med}(U\mid X)=0$ that have continuous positive densities, smooth in $X$, as in the regularity conditions of Chamberlain (1986).

**Theorem (Chamberlain 1986).** In this model the semiparametric efficiency bound for each free component of $\beta$ is infinite, equivalently the efficient information is

$$
I(\beta)=0.
$$

Hence no estimator of $\beta$ is both regular and $\sqrt{n}$-consistent.

**Remark.** The conclusion is driven by the weakness of the median restriction: under the stronger index restriction the information is positive in general, and the maximum score estimator, which uses only the median restriction, converges more slowly than root-n.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Expansion

- Construct smooth parametric submodels of the conditional error law preserving the median restriction.
- Compute the efficient score as the residual of the parametric score after projection on the nuisance tangent space.
- Show the nuisance tangent space is rich enough that the residual has zero variance, giving zero information.

## Sources

- G. Chamberlain (1986), [Asymptotic efficiency in semi-parametric models with censoring](https://doi.org/10.1016/0304-4076(86)90038-2), Journal of Econometrics 32, 189-218.
