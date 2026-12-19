# Variational inequality for generic small points

Let $K$ be a number field and let $X$ be a projective variety over $K$ of dimension $n-1$, where $n\ge1$. Let $\overline L$ be an integrable semipositive adelically metrized line bundle with [ample](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md) underlying [line bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $L$, and set $D=\deg_L(X)>0$. Let $(x_m)_{m\ge1}$ be a [generic sequence of small algebraic points](generic-sequence-of-small-points.md) with respect to $\overline L$. For $\overline M=\overline L$ or a twist of it, use the normalized height

$$
h_{\overline M}(X)=\frac{c_1(\overline M)^n}{nD},
$$

where $c_1(\overline M)^n$ is the arithmetic intersection number. Write $h_{\overline M}(x)$ for the height of an algebraic point $x$, namely $c_1(\overline M|_{\bar x})/\deg(x)$, where $\bar x$ is its closed point on $X$ and $\deg(x)=[K(x):K]$.

Fix a place $v$ of $K$, let $K_v$ be its completion, let $\mathbb C_v$ be the completion of an algebraic closure of $K_v$, and fix an embedding $\overline K\to\mathbb C_v$. If $v$ is archimedean, put $A_v=X_v(\mathbb C)$, the complex analytic space associated to $X_{\mathbb C_v}$, and let $f:A_v\to\mathbb R$ extend to a smooth function on a projective manifold containing $A_v$. If $v$ is non-archimedean, put $A_v=X_v^{\mathrm{an}}$, the [Berkovich analytification](../../../nonarchimedean-geometry/berkovich-spaces/berkovich-analytification-of-schemes.md) of $X_{K_v}$, and let $f$ be a [model function](model-functions.md) on $A_v$.

For an archimedean $v$ take $\epsilon>0$ real; for a non-archimedean $v$ take $\epsilon>0$ rational. Let $\overline L(\epsilon f)$ be the twist with metric $\|s\|'_v=\|s\|_v e^{-\epsilon f}$ and unchanged metrics at the other places. Then

$$
\liminf_{m\to\infty}h_{\overline L(\epsilon f)}(x_m)
\ge h_{\overline L(\epsilon f)}(X)+O(\epsilon^2).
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
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)

## Expansion

Define adelic metrics on a line bundle over $X$ (used without definition in Yuan, §5.1, citing Zhang).

Define semipositive adelic metrics (Yuan, §5.1).

Define integrable adelically metrized line bundles (Yuan, §5.1).

Define the arithmetic intersection number $c_1(\overline M)^n$ of an integrable adelically metrized line bundle $\overline M$ on $X$ (used without definition in Yuan, §5.1, citing Zhang).

Prove that, for $v$ archimedean and an archimedean place $w_0$ of $K$, the bound of [Adelic-volume bound for an archimedean twist](archimedean-twisted-adelic-volume-bound.md) gives, for all large $N$, a nonzero section $s$ of $NL$ with $\log\|s\|'_{w_0}\le\bigl(-h_{\overline L(\epsilon f)}(X)+O(\epsilon^2)\bigr)N+o(N)$ and $\log\|s\|'_w\le0$ for every place $w\ne w_0$, where $\|\cdot\|'$ is the metric of $\overline L(\epsilon f)$ (used without proof in Yuan, §5.2, citing the adelic Minkowski theorem of Bombieri and Gubler, Appendix C).

Define a global projective $O_K$-model $(\mathcal X,\mathcal M)$ of $(X,\mathcal O_X)$ and the formal metric on $\mathcal O_{X_v^{\mathrm{an}}}$ it induces by completion along a uniformizer of $O_{K_v}$ (Yuan, §5.3).

Prove that the line bundle $\mathcal M$ of a global projective $O_K$-model $(\mathcal X,\mathcal M)$ of $(X,\mathcal O_X)$ is a difference of two ample Hermitian line bundles on $\mathcal X$ (used without proof in Yuan, §5.3).

Prove that, for $v$ non-archimedean and $f$ a model function induced by a global projective $O_K$-model, the bound of [Adelic-volume bound for an archimedean twist](archimedean-twisted-adelic-volume-bound.md) holds for $\overline L(\epsilon f)$ with rational $\epsilon>0$ (asserted in Yuan, §5.3, by reference to the proof of Lemma 5.3).

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, <https://doi.org/10.1007/s00222-008-0127-9>; arXiv copy, <https://arxiv.org/abs/math/0612424>, §5.1; §5.2, the conclusion following Lemma 5.3; §5.3, “Proof of Equidistribution.”
- E. Bombieri and W. Gubler, *Heights in Diophantine geometry*, New Mathematical Monographs 4, Cambridge University Press, 2006, Appendix C.
