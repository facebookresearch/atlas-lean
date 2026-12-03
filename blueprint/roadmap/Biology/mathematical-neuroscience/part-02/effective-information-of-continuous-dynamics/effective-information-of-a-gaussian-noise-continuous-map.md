# Effective information of a Gaussian-noise continuous map

**Setting.** Let $\mu : \mathbb R^n \to \mathbb R^n$ be a continuously differentiable ($C^1$) map (for example, a trained neural network approximating one step of a dynamics) and model the next state as

$$p(Y \mid X) = \frac{1}{(2\pi)^{n/2}|\Sigma|^{1/2}}\exp\Big(-\tfrac12(Y - \mu(X))^{\top}\Sigma^{-1}(Y - \mu(X))\Big), \qquad \Sigma = \mathrm{diag}(\sigma_1^2, \dots, \sigma_n^2).$$

The **effective information** at scale $L$ is the mutual information between input and output when the input is set by the intervention $do(X \sim U([-L, L]^n))$:

$$\mathrm{EI}_L(\mu) = I\big(do(X \sim U([-L,L]^n));\,Y\big).$$

**Theorem.** (i) (Approximation.) If $\mu$ is injective on $[-L,L]^n$ and $\det \partial\mu(X) \neq 0$ for all $X \in [-L,L]^n$, then for large $L$, with noise small relative to the scale on which $\mu$ varies,

$$\mathrm{EI}_L(\mu) \ \approx\ n\ln(2L) + \mathbb E_{X \sim U([-L,L]^n)}\ln\big|\det \partial\mu(X)\big| - \frac{n}{2}\big(1 + \ln(2\pi)\big) - \sum_{i=1}^{n}\ln\sigma_i .$$

This is an approximation in the sense of the source, which states it for "L ... a big integer" and gives no error term or rate; the page claims no limit statement and no error bound. With $\mu$ only differentiable the right-hand side can even be $-\infty$: a one-dimensional injective differentiable $\mu$ with $\mu' > 0$ can have $\mathbb E\ln|\mu'(X)| = -\infty$, which is why the page assumes $\mu \in C^1$, so that $\ln|\det\partial\mu|$ is continuous and bounded on the cube.

(ii) If $\mu$ is constant, then $\mathrm{EI}_L(\mu) = 0$ exactly. (The source states (ii) for every $\mu$ with everywhere singular Jacobian, but its proof covers only constant $\mu$; for $n \ge 2$ and $\mu(x) = (x_1, 0, \dots, 0)$, $\mathrm{EI}_L(\mu) = I(X_1; X_1 + \varepsilon_1)$ grows without bound in $L$.)

**Dimension-averaged quantities.** The dimension-averaged effective information $\mathrm{dEI}_L(\mu) = \mathrm{EI}_L(\mu)/n$ removes the explicit dependence on $n$:

$$\mathrm{dEI}_L(\mu) \approx \ln(2L) + \frac1n\mathbb E\ln|\det\partial\mu(X)| - \frac12\big(1 + \ln(2\pi)\big) - \frac1n\sum_{i}\ln\sigma_i ,$$

and the dimension-averaged causal emergence, the difference of $\mathrm{dEI}$ between a macro-level dynamics and the micro-level dynamics computed with the same $L$, cancels the divergent term $\ln(2L)$.

## Expansion

$I(X;Y) = H(Y) - H(Y \mid X)$. The conditional entropy of a Gaussian with covariance $\Sigma$ is $\frac n2\ln(2\pi e) + \sum_i\ln\sigma_i$, independent of $X$. For small noise, $Y \approx \mu(X)$ with $X$ uniform of entropy $n\ln(2L)$, and the change-of-variables formula for an injective $C^1$ map with nonsingular Jacobian gives $H(\mu(X)) = H(X) + \mathbb E\ln|\det\partial\mu(X)|$. Replacing $H(Y)$ by $H(\mu(X))$ and subtracting yields (i); that replacement is the heuristic step, which the source does not quantify. If $\mu$ is constant, $Y$ is independent of $X$ and the mutual information vanishes; for a nonconstant $\mu$ with everywhere singular Jacobian the differential-entropy approximation degenerates and the effective information need not vanish. Dividing by $n$ and taking differences of macro- and micro-level values removes the dependence on dimension and on $L$.

## Sources

- J. Zhang, K. Liu, "Neural information squeezer for causal emergence", Entropy (2022), Section 3.3.3 (Theorem 1, Eqs. (15)–(18), Definitions 6 and 7) and the appendix proof of Theorem 1, <https://doi.org/10.3390/e25010026>, PMCID PMC9858212.
