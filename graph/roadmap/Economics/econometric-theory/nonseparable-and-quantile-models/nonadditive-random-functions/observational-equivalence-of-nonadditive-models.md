# Nonadditive models are identified up to a monotone transformation of the unobservable

In the [nonadditive model](nonadditive-model.md), suppose $m(x, E) = \mathbb{R}$ for every $x \in A$, so that the inverse function $v$ is defined on all of $A \times \mathbb{R}$, as the source's statement presupposes; let $\Gamma$ be a set of continuous, strictly increasing distribution functions and $V$ a set of continuous functions on $A \times \mathbb{R}$ containing $v$, each strictly increasing in its second argument.

**Theorem.** Two functions $v, \tilde v \in V$ are observationally equivalent if and only if there is a strictly increasing function $g : v(A, \mathbb{R}) \to \mathbb{R}$ with $\tilde v = g \circ v$ on $A \times \mathbb{R}$.

Equivalently, $\tilde m$ and $m$ are observationally equivalent exactly when $\tilde m(x, g(\varepsilon)) = m(x, \varepsilon)$ for some strictly increasing $g$, and then $(g \circ v, F_\varepsilon \circ g^{-1})$ and $(v, F_\varepsilon)$ generate the same distribution of $(Y, X)$. The proof rests on the identity $F_{Y \mid X = x}(y) = F_\varepsilon(v(x, y))$ for $f_X(x) > 0$, which follows from independence and monotonicity. Ratios of derivatives of $v$ are therefore identified without any normalization, and fixing $m(\bar x, \varepsilon) = \varepsilon$ at one value $\bar x$ is one way to choose $g$.

## Depends on

- [Nonadditive model with a monotone unobservable](nonadditive-model.md)

## Proof depends on

No page prerequisites beyond those under Depends on. The proof on the source page uses the identity $F_{Y \mid X = x}(y) = F_\varepsilon(v(x, y))$, which follows from independence and monotonicity, and the invertibility of continuous strictly increasing distribution functions.

## Sources

- R. L. Matzkin, "Nonparametric estimation of nonadditive random functions", *Econometrica* 71(5):1339–1375, 2003, <https://doi.org/10.1111/1468-0262.00452>: Section 2, Lemma 1 and its proof, equations (2.2)–(2.4) and the discussion after the lemma.
