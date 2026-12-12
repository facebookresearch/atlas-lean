# Pakes-Pollard asymptotics of optimization estimators with nonsmooth criteria

Estimators that nearly minimize the norm of a possibly discontinuous sample moment function are root-n asymptotically normal when the population moment is differentiable and the centered sample moment is stochastically equicontinuous, covering simulation estimators.

**Setting.** Let $G_n(\theta)$ be random and $G(\theta)$ deterministic, both $\mathbb R^m$-valued on $\Theta\subseteq\mathbb R^p$, with $G(\theta_0)=0$ for an interior $\theta_0$. Let $\hat\theta_n\xrightarrow{p}\theta_0$ satisfy $\|G_n(\hat\theta_n)\|\le\inf_{\theta\in\Theta}\|G_n(\theta)\|+o_p(n^{-1/2})$.

**Theorem (Pakes and Pollard 1989).** Suppose

- $G$ is differentiable at $\theta_0$ with derivative $\Gamma$ of full column rank $p$;
- for every sequence $\delta_n\downarrow0$,

    $$
    \sup_{\|\theta-\theta_0\|\le\delta_n}\frac{\|G_n(\theta)-G(\theta)-G_n(\theta_0)\|}{n^{-1/2}+\|G_n(\theta)\|+\|G(\theta)\|}=o_p(1);
    $$

- $\sqrt n\,G_n(\theta_0)\xrightarrow{d}N(0,V)$.

Then

$$
\sqrt n(\hat\theta_n-\theta_0)\xrightarrow{d}N\bigl(0,(\Gamma'\Gamma)^{-1}\Gamma'V\Gamma(\Gamma'\Gamma)^{-1}\bigr).
$$

**Remark.** Replacing $\|\cdot\|$ by $\|A_n\cdot\|$ with $A_n\xrightarrow{p}A$ nonsingular gives the GMM form with $W=A'A$. The equicontinuity condition holds for sample averages $G_n(\theta)=n^{-1}\sum_ig(Z_i,\theta)$ of a Euclidean class with square-integrable envelope and $E\|g(Z,\theta)-g(Z,\theta_0)\|^2\to0$ as $\theta\to\theta_0$, even if $g$ is discontinuous in $\theta$.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

None.

## Sources

- A. Pakes, D. Pollard (1989). [Simulation and the Asymptotics of Optimization Estimators](https://doi.org/10.2307/1913622). *Econometrica* 57, 1027.
