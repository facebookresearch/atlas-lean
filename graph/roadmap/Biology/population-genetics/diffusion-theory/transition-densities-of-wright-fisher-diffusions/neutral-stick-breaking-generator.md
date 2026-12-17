# Neutral Wright–Fisher generator in stick-breaking coordinates

Let $K\ge 2$ be an integer, let $\theta\in(0,\infty)^K$, and let $\mathcal L_0$ be the neutral $K$-allele Wright–Fisher backward differential operator with parent-independent mutation parameters $\theta$. In the first $K-1$ simplex coordinates the second-order and first-order coefficients are $x_i(\delta_{ij}-x_j)/2$ in the double sum and $(\theta_i-x_i\sum_{j=1}^K\theta_j)/2$ in the single sum, respectively, where $1\le i,j\le K-1$ for the second-order coefficients and $\delta_{ij}$ is the Kronecker delta. For $x$ in the open simplex $\Delta_{K-1}^{\circ}=\{x\in(0,\infty)^{K-1}:\sum_{j=1}^{K-1}x_j<1\}$, use the coordinates $\xi\in(0,1)^{K-1}$ and their inverse given by

$$
\xi_i(x)=\frac{x_i}{1-\sum_{k=1}^{i-1}x_k},\qquad x_i(\xi)=\xi_i\prod_{k=1}^{i-1}(1-\xi_k),\qquad 1\le i\le K-1.
$$

For any twice continuously differentiable $\widetilde f:(0,1)^{K-1}\to\mathbb R$, put $f(x)=\widetilde f(\xi(x))$. Then

$$
(\mathcal L_0 f)(x(\xi))=\frac12\sum_{i=1}^{K-1}\frac{\xi_i(1-\xi_i)\,\partial_{\xi_i}^2\widetilde f(\xi)+(\theta_i-\Theta_{i-1}\xi_i)\,\partial_{\xi_i}\widetilde f(\xi)}{\prod_{k=1}^{i-1}(1-\xi_k)}.
$$

Here $\Theta_{i-1}=\sum_{j=i}^K\theta_j$, $\partial_{\xi_i}$ denotes differentiation in the $i$th cube coordinate, and empty sums and products are zero and one, respectively.

## Depends on

- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)

## Proof depends on

None.

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 2.1, equation (1) and neutral coefficients; Appendix B, coordinate map and inverse preceding (B.1), Lemma 7 and equation (B.2).
