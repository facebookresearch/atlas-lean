# Orthogonality decoupling for moment-curve intervals

Let $n\ge2$ and $M\ge1$ be integers, let $R>0$, let $B_R\subset\mathbb R^n$ be a ball of radius $R$, and let $g\in L^1([0,1])$ be complex valued. For each $i=1,\ldots,M$, let $\mathcal J_i$ be a collection of pairwise disjoint intervals in $[0,1]$, each of length a positive integer multiple of $R^{-1}$. Subdivide each such interval into intervals $\Delta$ of length $R^{-1}$, and denote the resulting collection by $\mathcal D_i$. Then

$$
\left[
\prod_{i=1}^M
\left(\sum_{J\in\mathcal J_i}
\|E_J^{(n)}g\|_{L^2_\sharp(w_{B_R})}^2\right)^{1/2}
\right]^{1/M}
\lesssim
\left[
\prod_{i=1}^M
\left(\sum_{\Delta\in\mathcal D_i}
\|E_\Delta^{(n)}g\|_{L^2_\sharp(w_{B_R})}^2\right)^{1/2}
\right]^{1/M}.
$$

Empty collections are allowed, with an empty sum equal to zero. The symbol $\lesssim$ denotes an inequality up to a constant independent of the scale, ball and function, depending only on the dimension and the Lebesgue index.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)

## Proof depends on

- The weighted-to-local comparison invoked in the proof of Lemma 8.1.
- The positive Schwartz cutoff with the Fourier support properties specified in that proof.
- The $L^2$ orthogonality step in the proof of Lemma 8.1.

## Expansion

State the weighted-to-local comparison, cutoff input, and Fourier-support orthogonality result on separate pages. The comparison lemma invoked in the proof has no statement here.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 2 and Section 8, Lemma 8.1 and its proof, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
