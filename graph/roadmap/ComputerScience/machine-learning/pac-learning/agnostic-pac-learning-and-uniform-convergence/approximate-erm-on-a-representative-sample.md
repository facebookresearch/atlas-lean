# Approximate empirical risk minimization on a representative sample

Let $C$ be a nonempty hypothesis class, $Z$ a measurable space of examples
and $\ell$ a real loss with $\ell(h,z)\ge 0$ for all $h\in C$ and $z\in Z$.
Write $L_S$ for empirical risk on a sample $S\in Z^m$ of size $m\ge 1$ and
$L_D$ for expected risk under a probability distribution $D$ on $Z$.

Let $\eta\ge 0$ and $\varepsilon\in\mathbb R$. Suppose $S$ is
$\varepsilon$-representative for $C$ and $D$. For each $h\in C$ this means
$\ell(h,\cdot)$ is integrable under $D$ and $|L_S(h)-L_D(h)|\le\varepsilon$.
If $\hat h\in C$ satisfies
$L_S(\hat h)\le L_S(h)+\eta$ for every $h\in C$, then

$$
L_D(\hat h)\le L_D(h)+2\varepsilon+\eta
\qquad\text{for every }h\in C.
$$

## Depends on

- [Uniform convergence property and eps-representative samples](uniform-convergence-property-and-eps-representative-samples.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None.

## Expansion

First compare the case $\eta=0$ with Lemma 4.2 of the cited book. This
comparison remains open. Check that the two risk deviations contribute
at most $2\varepsilon$ in total and that the optimization error enters once.

## Related topics

- [Empirical risk minimization under a uniform deviation bound](../../generalization-bounds-and-concentration/risk-le-add-two-mul-of-forall-abs-sub-le.md), for $\eta=0$

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014, Definitions 4.1 and 4.3, for representative samples and uniform convergence, and Lemma 4.2 and Corollary 4.4, for exact minimizers (not read; unverified). The form given here and its proof are derived here.
