# The psi-transform for a convex calibrated loss

Let $\phi:\mathbb R\to[0,\infty)$ be convex and classification-calibrated. For convex losses this calibration hypothesis means that $\phi$ is differentiable at zero with $\phi'(0)<0$. Write $C_\eta$ for the conditional risk at positive-label probability $\eta$, $H(\eta)$ for its infimum over real scores and $\psi$ for the psi-transform of $\phi$.

For every $\eta\in[0,1]$,

$$
\psi(2\eta-1)
=\inf_{\alpha\in\mathbb R,\ \alpha(2\eta-1)\le 0} C_\eta(\alpha)-H(\eta)
=\phi(0)-H(\eta).
$$

Thus the constrained infimum $H^-(\eta)$ is $\phi(0)$: every score with $\alpha(2\eta-1)\le 0$ has conditional risk at least $\phi(0)$, with equality at zero.

## Depends on

- [The psi-transform of a margin loss](psi-transform.md)
- [Conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Optimal conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [Optimal conditional surrogate risk with the wrong sign](../../../supervised-learning/classification-calibrated-losses/wrong-sign-risk.md)
- [Classification-calibrated loss](../../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)
- [Classification calibration of convex margin surrogates](../../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [Classification-calibrated convex losses have negative slope at 0](../../../supervised-learning/classification-calibrated-losses/differentiable-at-and-deriv-neg-of-is-cl.md)
- The tangent inequality at zero for $\phi$, concavity of $H$ on $[0,1]$ and the convex minorant description of $\psi$.

## Sources

- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Convexity, Classification, and Risk Bounds*](https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf), authors’ version of 1 July 2005, §2.3, Theorem 4, p. 13, Lemma 6(2), p. 14, and Appendix A, pp. 43–44 and 46–47 (concavity, constrained infimum and transform). Journal of the American Statistical Association 101 (2006), 138–156 (not read; unverified).
