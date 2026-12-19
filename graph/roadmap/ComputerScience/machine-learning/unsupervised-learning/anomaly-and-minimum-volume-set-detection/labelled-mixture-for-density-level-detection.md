# Labelled mixture for density level detection

For probability measures $Q,\mu$ on a measurable space $X$ and $0<s<1$, form the law
$P=Q\ominus_s\mu$ on $X\times\{-1,1\}$ with the product σ-algebra and discrete labels.
For every measurable $A$ set

$$
P(A)=sQ\{x:(x,1)\in A\}+(1-s)\mu\{x:(x,-1)\in A\}.
$$

A measurable score $f:X\to\mathbb R$ predicts $d_f(x)=1$ if $f(x)>0$ and $-1$ otherwise.
Write $R_P(f)=P\{(x,y):d_f(x)\ne y\}$ for its classification risk and
$R_P^*=\inf_g R_P(g)$ for the Bayes risk, with $g$ ranging over all measurable real scores on $X$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)

## Proof depends on

None.

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Definition 1, p. 213, and the risk definitions before Proposition 2, p. 214.
