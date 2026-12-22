# Automatic Fatou property of law-invariant convex risk measures

Let $(\Omega,\mathcal{F},P)$ be an atomless probability space: every $A\in\mathcal{F}$ with $P(A)>0$ contains some $B\in\mathcal{F}$ with $0\lt P(B)\lt P(A)$. A convex risk measure $\rho$ on $L^\infty(\Omega,\mathcal{F},P)$ is law-invariant if $\rho(X)=\rho(Y)$ whenever $X$ and $Y$ have the same distribution under $P$, and the Fatou property is as defined for the [robust representation](../monetary-risk-measures/follmer-schied-fatou-representation.md).

**Theorem (Jouini, Schachermayer and Touzi, 2006; Svindland, 2010).** Every law-invariant convex risk measure on $L^\infty(\Omega,\mathcal{F},P)$ has the Fatou property.

Jouini, Schachermayer and Touzi proved this on standard probability spaces, that is, atomless probability spaces for which $L^2(\Omega,\mathcal{F},P)$ is separable. Svindland extended it to arbitrary atomless probability spaces. By the robust representation under the Fatou property, every such risk measure is therefore represented by probability measures absolutely continuous with respect to $P$.

## Depends on

- [Monetary and convex risk measures](../monetary-risk-measures/monetary-and-convex-risk-measures.md)
- [Robust representation of convex risk measures under the Fatou property](../monetary-risk-measures/follmer-schied-fatou-representation.md)

## Expansion

The theorem is to be broken into the following child statements.

- Norm continuity: a real-valued convex risk measure on $L^\infty$ is Lipschitz for the norm of $L^\infty$, so its acceptance set is norm closed.
- Standard probability spaces (Jouini, Schachermayer and Touzi): a law-invariant concave function on $L^\infty$ that is upper semicontinuous for the norm topology is upper semicontinuous for the weak* topology $\sigma(L^\infty,L^1)$.
- General atomless spaces (Svindland): the same conclusion for law-invariant quasiconvex functions on $L^\infty$ that are lower semicontinuous for the norm topology, on an arbitrary atomless probability space.
- Conclusion: applied to $\rho$, these give a weak* closed acceptance set, which by the robust representation under the Fatou property is equivalent to the Fatou property.

## Sources

- Elyès Jouini, Walter Schachermayer and Nizar Touzi, "Law invariant risk measures have the Fatou property", in *Advances in Mathematical Economics*, Vol. 9, Springer, 2006, pp. 49–71.
- Gregor Svindland, "Continuity properties of law-invariant (quasi-)convex risk functions on $L^\infty$", *Mathematics and Financial Economics* 3:39–43, 2010.
