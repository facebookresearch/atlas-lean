# Lewbel special-regressor identification of binary choice

A special regressor that enters the latent index additively, has large support and is conditionally independent of the error identifies binary choice coefficients by a density-weighted transformation of the outcome, allowing unknown heteroskedasticity.

**Setting.** Let $D=\mathbf{1}\{X^\top\beta+V+e>0\}$ with $X\in\mathbb{R}^k$, scalar special regressor $V$ and error $e$. Assume: (a) $E[XX^\top]$ is nonsingular and $E[Xe]=0$; (b) given $X$, $V$ has a conditional density $f(v\mid X)$, positive on an interval $[L,K]$ with $L<0<K$ that contains the support of $-(X^\top\beta+e)$ given $X$; (c) $V$ and $e$ are conditionally independent given $X$; (d) $E\lVert X\rVert\lvert T\rvert<\infty$ for $T$ below.

**Theorem (Lewbel 2000).** With

$$
T=\frac{D-\mathbf{1}\{V>0\}}{f(V\mid X)},
$$

one has $E[T\mid X,e]=X^\top\beta+e$, hence

$$
\beta=E[XX^\top]^{-1}E[XT].
$$

If instead $Z$ satisfies $E[Ze]=0$, $E[ZX^\top]$ is square and nonsingular, $V$ has density $f(v\mid Z)$ with the support property, and $V$ is independent of $(X,e)$ given $Z$, then with $T=(D-\mathbf{1}\{V>0\})/f(V\mid Z)$, $\beta=E[ZX^\top]^{-1}E[ZT]$.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Sources

- A. Lewbel (2000), [Semiparametric qualitative response model estimation with unknown heteroscedasticity or instrumental variables](https://doi.org/10.1016/s0304-4076(00)00015-4), Journal of Econometrics 97, 145-177.
