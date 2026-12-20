# Klein-Spady efficient semiparametric binary choice estimator

Maximizing a quasi-likelihood built from kernel estimates of the choice probability given the index estimates binary choice coefficients at the root-n rate and attains the semiparametric efficiency bound under the index restriction.

**Setting.** Let $(Y_i,X_i)$ be i.i.d., $Y\in\{0,1\}$, with $P(Y=1\mid X)=G(V)$, $V=X_1+X_2^\top\theta_0$, under the index restriction and scale normalization of the binary response model, $G$ differentiable and unknown, $\theta_0$ interior to a compact $\Theta$. Let $\hat G_{-i}(\cdot;\theta)$ be a leave-one-out bias-reducing kernel estimate of $P(Y=1\mid X_1+X_2^\top\theta)$ and $\tau_i$ a trimming indicator on a set $A$ where $G$ lies in $[c,1-c]$ for some $c>0$ and the index density is bounded away from zero.

**Theorem (Klein and Spady 1993).** Under the identification, smoothness and bandwidth conditions of Klein and Spady (1993), take the trimming event to be measurable with respect to the true index for the displayed efficiency calculation, and clip estimated probabilities to $[c/2,1-c/2]$ (asymptotically inactive on the trimmed region in a neighborhood of $\theta_0$). The maximizer $\hat\theta$ of

$$
\sum_{i=1}^n\tau_i\big\{Y_i\log\hat G_{-i}(V_i(\theta);\theta)+(1-Y_i)\log(1-\hat G_{-i}(V_i(\theta);\theta))\big\}
$$

satisfies $\sqrt{n}(\hat\theta-\theta_0)\xrightarrow{d}N(0,\Omega)$ with $\tilde X_2=X_2-E[X_2\mid V]$ and

$$
\Omega=\Big\{E\Big[\mathbf{1}_A\frac{G'(V)^2}{G(V)(1-G(V))}\tilde X_2\tilde X_2^\top\Big]\Big\}^{-1},
$$

the inverse being assumed to exist. This equals the semiparametric efficiency bound for the model on $A$.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Expansion

- Establish uniform consistency of $\hat G_{-i}$ and of its derivative in $\theta$ on the trimming set.
- Show consistency of $\hat\theta$ from identification of the population quasi-likelihood.
- Linearize the score, showing kernel errors are negligible at the root-n scale, and compare the variance with the efficiency bound.

## Sources

- R. W. Klein and R. H. Spady (1993), [An Efficient Semiparametric Estimator for Binary Response Models](https://doi.org/10.2307/2951556), Econometrica 61(2), 387-421.
