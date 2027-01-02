# Finite-extension invariance of the period bound data

Let $(A,L)$ be a polarized abelian variety of dimension $g\ge 1$ over a number field $k$. For each embedding $\sigma:k\hookrightarrow\mathbb C$, choose a proper abelian subvariety $B[\sigma]\subsetneq A_\sigma$, with the choices at conjugate embeddings corresponding under complex conjugation. Put $\delta_\sigma=\delta(A_\sigma,L_\sigma,B[\sigma])$ and $\xi_\sigma=(x/x(B[\sigma]))^{\operatorname{codim} B[\sigma]}$, where $x$ is the degree ratio of $(A,L)$. For a finite extension $K/k$, take $(A_K,L_K)$ and assign $B[\tau]=B[\tau|_k]$ under the canonical identification $(A_K)_\tau=A_{\tau|_k}$ for each embedding $\tau:K\hookrightarrow\mathbb C$. The lifted choices satisfy the same conjugation condition: restriction gives $\bar\tau|_k=\overline{\tau|_k}$, and the canonical identifications carry the conjugation isomorphism over $K$ to the one for the restricted embeddings. Thus $B[\bar\tau]$ and $B[\tau]$ correspond under complex conjugation. This base change preserves $g$, $\deg_L A=(L^g)$, $x$, and $h(A)=h_F(A)+(g/2)\log\pi$, where $h_F$ is the stable Faltings height. It also preserves both normalized averages

$$\frac{1}{[k:\mathbb Q]}\sum_{\sigma:k\hookrightarrow\mathbb C}\left(\frac{\xi_\sigma}{\delta_\sigma}\right)^2\qquad\text{and}\qquad\frac{1}{[k:\mathbb Q]}\sum_{\sigma:k\hookrightarrow\mathbb C}\log\deg_{L_\sigma}B[\sigma],$$

where the degree of $B[\sigma]$ is the top self-intersection of the restricted polarization, with degree $1$ for $\{0\}$. On the $K$-side the sums run over all embeddings of $K$ and have denominator $[K:\mathbb Q]$. Each embedding $\sigma$ of $k$ has exactly $[K:k]$ extensions to $K$, all with the same summands as $\sigma$.

## Depends on

- [Abelian Scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [The degree ratio of a polarized abelian variety](degree-ratio.md)
- [Avoidance and essential minima](essential-minimum.md)
- [Complex conjugation is an antilinear isometry of the tangent spaces](complex-conjugation-isometry.md)
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)

## Proof depends on

- [The stable Faltings height is invariant under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md)

## Sources

- É. Gaudron and G. Rémond, Théorème des périodes et degrés minimaux d'isogénies, Comment. Math. Helv. 89 (2014), 343–403, doi:10.4171/CMH/322, arXiv:1105.1230v1, §4.3.2, p. 14.
