# Derivative of the Boolean noise test

For a real table on the uniform $n$-bit sign cube, the derivative of noise stability at
$r$ is the sum over coordinates $i$ and frequencies $S$ containing $i$ of
$r^{\max\{|S|-1,0\}}\widehat f(S)^2$. At zero this is singleton Fourier weight, and at
one it is total influence. Thus for sign-valued tables the disagreement probability at
flip rate $t$, written $(1-\operatorname{Stab}_{1-2t}(f))/2$, has derivative at zero
equal to total influence. Derivatives are of the polynomial extensions, so endpoints
also give the corresponding one-sided rates of change.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 2.51, p. 56, gives the endpoint derivatives; Fact 2.53 and Definition 2.52, p. 57, identify the derivative with stable influence in the noise-parameter range. The derivative identity for the entire real polynomial extension is proved here.
