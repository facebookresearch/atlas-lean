# Variational inequality for generic small points

**Theorem.** Let $K$ be a number field and let $X$ be a projective variety over $K$ of dimension $n-1$, where $n\ge1$. Let $\overline L$ be an integrable semipositive adelically metrized line bundle with [ample](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md) underlying [line bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $L$, and set $D=\deg_L(X)>0$. Let $(x_m)_{m\ge1}$ be a [generic sequence of small algebraic points](generic-sequence-of-small-points.md) with respect to $\overline L$. For $\overline M=\overline L$ or a twist of it, use the normalized height

$$
h_{\overline M}(X)=\frac{c_1(\overline M)^n}{nD},
$$

where $c_1(\overline M)^n$ is the arithmetic intersection number. Write $h_{\overline M}(x)$ for the height of an algebraic point $x$, namely $c_1(\overline M|_{\bar x})/\deg(x)$, where $\bar x$ is its closed point on $X$ and $\deg(x)=[K(x):K]$.

Fix a place $v$ of $K$, let $K_v$ be its completion, let $\mathbb C_v$ be the completion of an algebraic closure of $K_v$, and fix an embedding $\overline K\to\mathbb C_v$. If $v$ is archimedean, put $A_v=X_v(\mathbb C)$, the complex analytic space associated to $X_{\mathbb C_v}$, and let $f:A_v\to\mathbb R$ extend to a smooth function on a projective manifold containing $A_v$. If $v$ is non-archimedean, put $A_v=X_v^{\mathrm{an}}$, the [Berkovich analytification](../../../nonarchimedean-geometry/berkovich-spaces/berkovich-analytification-of-schemes.md) of $X_{K_v}$, and let $f$ be a [model function](model-functions.md) on $A_v$.

Let $O(x)$ be the Galois orbit of $x$ under $\operatorname{Gal}(\overline K/K)$ and let

$$
\mu_{v,x}=\frac{1}{\deg(x)}\sum_{z\in O(x)}\delta_z
$$

on $A_v$, where $\delta_z$ is the Dirac measure at the image of $z$ in $A_v$ under the fixed embedding. Let $c_1(\overline L)_v^{n-1}$ be the canonical measure on $A_v$.

For an archimedean $v$ take $\epsilon>0$ real; for a non-archimedean $v$ take $\epsilon>0$ rational. Let $\overline L(\epsilon f)$ be the twist with metric $\|s\|'_v=\|s\|_v e^{-\epsilon f}$ and unchanged metrics at the other places. Then

$$
\liminf_{m\to\infty}h_{\overline L(\epsilon f)}(x_m)
\ge h_{\overline L(\epsilon f)}(X)+O(\epsilon^2).
$$

Moreover,

$$
\lim_{m\to\infty}\int_{A_v}f\,d\mu_{v,x_m}
=\frac{1}{D}\int_{A_v}f\,c_1(\overline L)_v^{n-1}.
$$

## Depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Berkovich analytification of a scheme of locally finite type](../../../nonarchimedean-geometry/berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Model functions on a compact strictly analytic Berkovich space](model-functions.md)
- [Line Bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Is Ample Line](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)

## Proof depends on

- [Adelic-volume bound for an archimedean twist](archimedean-twisted-adelic-volume-bound.md)
- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-volumes/yuan-inequality.md)
- [Global-model realization of formal metrics](global-model-realization-of-formal-metrics.md)
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md), for the small-section argument followed by Yuan.
- The adelic Minkowski theorem, cited by Yuan.
- The first-order height and intersection formulas for the twist in Yuan's §§5.2–5.3.
- The decomposition into a difference of ample metrized line bundles used for the finite-place twist.

## Expansion

- Define the continuity and coherence conditions for adelic metrics invoked in the setting.
- State and prove the adelic Minkowski theorem cited in the small-section argument.
- State the twisted-height and intersection formulas used by the variational argument.
- State the ample decomposition and the extension of the adelic-volume bound to a model-function twist at a non-archimedean place.

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, <https://doi.org/10.1007/s00222-008-0127-9>; arXiv copy, <https://arxiv.org/abs/math/0612424>, §5.1 for heights and orbit measures; §5.2, the conclusion following Lemma 5.3; §5.3, “Proof of Equidistribution.”
