# Conditional expectation as an orthogonal projection in $L^2$

Let $(\Omega,\mathcal F,\mu)$ be a finite measure space and let
$\mathcal G\subseteq\mathcal F$ be a sub-$\sigma$-algebra. Let $E$ be a complete
normed real vector space that is also an inner-product space over a scalar
field $\mathbb k$ of real or complex type. Let $f:\Omega\to E$ be
$\mu$-almost everywhere strongly measurable with square-integrable norm, and
write $[f]$ for its class in $L^2(\mu;E)$. Let $P_{\mathcal G}$ be the orthogonal
projection onto the closed subspace of $L^2(\mu;E)$ consisting of classes with
a strongly $\mathcal G$-measurable representative. Then a representative of
$P_{\mathcal G}[f]$ agrees $\mu$-almost everywhere with the usual conditional
expectation:

$$
P_{\mathcal G}[f]=\mathbb E_\mu[f\mid\mathcal G]\qquad\mu\text{-almost everywhere}.
$$

Here the projection acts on an equivalence class, and the equality is of
functions up to $\mu$-null sets, not a pointwise identity. Square integrability
implies integrability because $\mu$ is finite.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 4.1.15 and the following remark, p. 213 in the [author's January 2019 PDF](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) (the real-valued probability-space case).
