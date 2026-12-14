# Adelic-volume bound for an archimedean twist

**Lemma.** Let $K$ be a number field, let $X$ be a projective variety over $K$ of dimension $n-1$, where $n \ge 1$, and let $\overline L$ be a semipositive adelically metrized line bundle on $X$ with [ample](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md) underlying [line bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $L$. Let $v$ be an archimedean place of $K$, and let $X_v(\mathbb C)$ be the complex analytic space associated to $X_{\mathbb C_v}$, where $\mathbb C_v=\mathbb C$ is the completion of an algebraic closure of $K_v$. Let $f:X_v(\mathbb C)\to\mathbb R$ be smooth, meaning that it extends to a smooth function on a projective manifold containing $X_v(\mathbb C)$. For $\epsilon>0$, let $\overline L(\epsilon f)$ have underlying line bundle $L$, metric $\|s\|'_v=\|s\|_v e^{-\epsilon f}$ at $v$, and the original metric at every other place. Writing $\chi$ for adelic volume and $c_1(\overline L(\epsilon f))^n$ for the arithmetic intersection number, one has

$$
\chi\bigl(N\overline L(\epsilon f)\bigr)
\ge
\frac{c_1(\overline L(\epsilon f))^n+O(\epsilon^2)}{n!}N^n+o(N^n)
\qquad (N\to\infty,\ N\in\mathbb Z_{>0}).
$$

The error term $O(\epsilon^2)$ is independent of $N$.

## Depends on

- [Line Bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Is Ample Line](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)

## Proof depends on

- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-volumes/yuan-inequality.md)
- The expression of the twist of the trivial bundle by $f$ as a difference of two ample Hermitian line bundles on an integral model.
- Passage from model metrics to a uniform limit of model metrics.

## Expansion

- Define the continuity and coherence conditions for adelic metrics invoked in the setting.
- Define Zhang's adelic volume $\chi$ for adelically metrized line bundles and its basic properties.
- State the integral-model decomposition and the passage to uniform limits used in the proof.

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, <https://doi.org/10.1007/s00222-008-0127-9>; arXiv copy, <https://arxiv.org/abs/math/0612424>, §5.2, Lemma 5.3 and its proof.
