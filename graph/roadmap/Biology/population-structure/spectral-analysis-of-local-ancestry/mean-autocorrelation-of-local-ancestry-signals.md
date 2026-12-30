# Mean autocorrelation of local ancestry signals

This page is about the average ancestry correlation over all pairs of positions in a genomic interval. It asks how this mean autocorrelation relates to the averaged ancestry signal in the spherical and the complex representations of local ancestry.

**Representations.** On a genomic interval $[0,L]$, let $p(l) = (p_1(l),\dots,p_K(l))$ be the probabilities that position $l$ descends from each of $K$ reference populations, $\sum_k p_k(l) = 1$. The *spherical representation* is

$$y(l) = \big(\sqrt{p_1(l)},\dots,\sqrt{p_K(l)}\big)^{\mathsf T},$$

a point on the unit sphere of $\mathbb{R}^K$ (${\mathsf T}$ denotes the transpose). The ancestry correlation between two positions is the Bhattacharyya coefficient $A(l_1,l_2) = y(l_1)^{\mathsf T} y(l_2) \in [0,1]$, with $A(l,l) = 1$. For $K = 2$ the *complex representation* is $z(l) = \sqrt{p_1(l)} + i\sqrt{p_2(l)}$ with $A(l_1,l_2) = z(l_1)\overline{z(l_2)}$, whose real part is the Bhattacharyya coefficient. Here $\|\cdot\|$ is the Euclidean norm on $\mathbb{R}^K$, and $|\cdot|$ is the modulus of a complex number.

**Theorem.** With the spherical or, for $K = 2$, the complex representation, the mean autocorrelation of the ancestry on $[0,L]$ is the squared norm (or squared modulus) of the average signal:

$$a := \frac{1}{L^2}\iint_{[0,L]^2} A(l_1,l_2)\,dl_1\,dl_2 = \Big\|\frac1L\int_0^L y(l)\,dl\Big\|^2 = \Big|\frac1L\int_0^L z(l)\,dl\Big|^2 .$$

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Appendix 1, the paragraph after Theorem 1: the quantity $a$ measures how similar the ancestry configurations are on average. It ignores where along the interval the configurations sit, so it says nothing about whether similar configurations are clustered together.

## Sources

- T. Xiong, X. Li, M. Yago, J. Mallet, "Admixture of evolutionary rates across a butterfly hybrid zone", eLife 11 (2022) e78135, Appendix 1, Definitions 1–5, Theorem 1 and the paragraph after it, <https://doi.org/10.7554/eLife.78135>, PMCID PMC9246367.
