# Abadie kappa-weighting identification of complier characteristics

Abadie showed that under the local average treatment effect assumptions any moment of outcomes, treatment and covariates among compliers is a weighted moment over the whole population with explicit kappa weights, identifying complier distributions and structural models for compliers.

**Setting.** The binary-instrument framework holds conditional on covariates $X$: exclusion, $(Y(0),Y(1),D(0),D(1))$ independent of $Z$ given $X$, monotonicity, $\Pr(D(1)=1\mid X)>\Pr(D(0)=1\mid X)$ almost surely, and overlap $0<\pi(X)<1$ almost surely with $\pi(X)=\Pr(Z=1\mid X)$. For the first identity let $g$ be measurable with $\mathbb{E}|g(Y,D,X)|+\mathbb{E}|\kappa g(Y,D,X)|<\infty$. For each potential-outcome identity assume $\mathbb{E}|\kappa_d g(Y,X)|<\infty$ and integrability of $g(Y(d),X)$ among compliers. Bounded $g$ is sufficient even without overlap bounded away from zero and one.

**Theorem (Abadie 2003).** With

$$
\kappa=1-\frac{D(1-Z)}{1-\pi(X)}-\frac{(1-D)Z}{\pi(X)},
$$

we have $\Pr(D(1)>D(0))=\mathbb{E}[\kappa]>0$ and

$$
\mathbb{E}[g(Y,D,X)\mid D(1)>D(0)]=\frac{\mathbb{E}[\kappa\,g(Y,D,X)]}{\mathbb{E}[\kappa]}.
$$

Similarly, with $\kappa_1=D(Z-\pi(X))/(\pi(X)(1-\pi(X)))$ and $\kappa_0=(1-D)(\pi(X)-Z)/(\pi(X)(1-\pi(X)))$, one has $\mathbb{E}[g(Y(d),X)\mid D(1)>D(0)]=\mathbb{E}[\kappa_d\,g(Y,X)]/\mathbb{E}[\kappa]$ for $d=0,1$, so complier potential-outcome distributions are identified.

**Proof.** Conditional on $X$, $\mathbb{E}[D(1-Z)g\mid X]/(1-\pi(X))$ equals the always-taker part of $\mathbb{E}[g\mid X]$ and $\mathbb{E}[(1-D)Zg\mid X]/\pi(X)$ the never-taker part; with no defiers the remainder is the complier part. Iterating expectations gives the result.

## Depends on

- [Potential outcomes with a binary instrument and compliance types](potential-outcomes-binary-instrument.md)

## Proof depends on

None.

## Sources

- [A. Abadie, Semiparametric instrumental variable estimation of treatment response models, Journal of Econometrics 113 (2003), 231-263](https://doi.org/10.1016/s0304-4076(02)00201-4)
