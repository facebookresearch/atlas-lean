# Lower-dimensional decoupling for moment-curve arcs

Let $n$ and $k$ be integers with $3\le k\le n$, let $2\le p<\infty$, let $I=[t_0,t_0+\sigma]\subseteq[0,1]$ with $\sigma>0$, and let $g\in L^1([0,1])$ be complex valued. Let $B\subset\mathbb R^n$ be a ball of radius $R>0$ satisfying $\sigma^{-(k-1)}\lesssim R$. At scales for which the interval sums and $V_{p,k-1}(\sigma)$ are defined, one has

$$
\|E_I^{(n)}g\|_{L^p_\sharp(w_B)}
\lesssim V_{p,k-1}(\sigma)
\left(
\sum_{\substack{J\subset I\\|J|=R^{-1/(k-1)}}}
\|E_J^{(n)}g\|_{L^p_\sharp(w_B)}^2
\right)^{1/2}.
$$

The sum is over an equal-length partition of $I$, requiring $\sigma R^{1/(k-1)}$ to be an integer. The symbol $\lesssim$ denotes an inequality up to a constant independent of the scale, ball and function, depending only on the dimension and the Lebesgue index.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- Lower-dimensional decoupling used in the proof of Lemma 8.2.
- The reduction to $R\sim\sigma^{-(k-1)}$ and bounded-distortion change of variables in that proof.
- The standard mollification arguments cited there from the works designated [BD3] or [BD4] by the source.

## Expansion

State the cited mollification input and the lower-dimensional transfer result on separate pages. Specify the interval convention at incompatible scales and the scale comparison needed for the general-radius reduction: the lemma displays $V_{p,k-1}(\sigma)$, whereas the displayed estimate in its $k=n=3$ proof uses $V_{p,2}(R^{-1/2})$.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 2 and Section 8, Lemma 8.2 and its proof, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
