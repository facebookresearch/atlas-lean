# The psi-transform of a margin loss

Let $\phi:\mathbb R\to[0,\infty)$ be a margin loss. At positive-label probability $\eta\in[0,1]$, the conditional risk of a score $\alpha\in\mathbb R$ is

$$
C_\eta(\alpha)=\eta\phi(\alpha)+(1-\eta)\phi(-\alpha).
$$

Write $H(\eta)$ for its infimum over all real scores, and $H^-(\eta)$ for the infimum subject to $\alpha(2\eta-1)\le 0$. The constraint includes zero and allows every score when $\eta=1/2$.

Define the conditional risk gap on $[-1,1]$ by

$$
\widetilde\psi(\theta)=H^-\!\left(\frac{1+\theta}{2}\right)-H\!\left(\frac{1+\theta}{2}\right).
$$

The **psi-transform** $\psi:[-1,1]\to[0,\infty)$ is the Fenchel biconjugate of $\widetilde\psi$ on this interval, that is, the greatest convex minorant of $\widetilde\psi$ there.

## Depends on

- [Conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Optimal conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [Optimal conditional surrogate risk with the wrong sign](../../../supervised-learning/classification-calibrated-losses/wrong-sign-risk.md)
- [Fenchel biconjugate](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-biconj.md)

## Proof depends on

None.

## Sources

- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Convexity, Classification, and Risk Bounds*](https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf), authors’ version of 1 July 2005, §2.2, pp. 8–9 (conditional risks), and §2.3, Definition 2 and the discussion following it, pp. 11–12 (transform on the signed interval). Journal of the American Statistical Association 101 (2006), 138–156 (not read; unverified).
