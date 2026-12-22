# DeepONet three-component error decomposition bound

For an $\alpha$-Hölder continuous target operator $\mathcal{G}^\dagger : \mathcal{X} \to \mathcal{Y}$ and any DeepONet $\mathcal{N} = \mathcal{R} \circ \mathcal{A} \circ \mathcal{E}$, the $L^2(\mu)$ approximation error in the $L^2(U)$ norm is bounded by a weighted sum of encoding error, finite-dimensional branch approximation error, and trunk reconstruction error.

Let $D \subset \mathbb{R}^d$ and $U \subset \mathbb{R}^n$ be bounded domains, let $\mathcal{X}$ and $\mathcal{Y}$ be separable Banach spaces with continuous embeddings $\mathcal{X} \hookrightarrow L^2(D)$ and $\mathcal{Y} \hookrightarrow L^2(U)$, let $\mu$ be a Borel probability measure on $\mathcal{X}$, and let $\mathcal{G}^\dagger : \mathcal{X} \to \mathcal{Y}$ be $\alpha$-Hölder continuous ($\alpha \in (0, 1]$) with constant $L_{\mathcal{G}} > 0$:

$$
\bigl\|\mathcal{G}^\dagger(u) - \mathcal{G}^\dagger(u')\bigr\|_{L^2(U)} \le L_{\mathcal{G}}\, \|u - u'\|_{\mathcal{X}}^\alpha \qquad \text{for all } u, u' \in \mathcal{X}.
$$

Let $\mathcal{N} = \mathcal{R} \circ \mathcal{A} \circ \mathcal{E}$ be a DeepONet with encoder $\mathcal{E} : \mathcal{X} \to \mathbb{R}^m$, branch network $\mathcal{A} : \mathbb{R}^m \to \mathbb{R}^p$, and Lipschitz reconstructor $\mathcal{R} : \mathbb{R}^p \to L^2(U)$ of Lipschitz constant $\operatorname{Lip}(\mathcal{R}) < \infty$. Choose any measurable decoder $\mathcal{D} : \mathbb{R}^m \to \mathcal{X}$ and any measurable projection $\mathcal{P} : L^2(U) \to \mathbb{R}^p$, and define the three component errors:

$$
\widehat{\mathcal{E}}_{\mathcal{E}} = \left(\int_{\mathcal{X}} \|\mathcal{D} \circ \mathcal{E}(u) - u\|_{\mathcal{X}}^{2}\,d\mu(u)\right)^{1/2},
$$

$$
\widehat{\mathcal{E}}_{\mathcal{A}} = \left(\int_{\mathcal{X}} \|\mathcal{A}(\mathcal{E}(u)) - (\mathcal{P} \circ \mathcal{G}^\dagger \circ \mathcal{D})(\mathcal{E}(u))\|_{\ell^2(\mathbb{R}^p)}^2\,d\mu(u)\right)^{1/2},
$$

$$
\widehat{\mathcal{E}}_{\mathcal{R}} = \left(\int_{\mathcal{X}} \|(\mathcal{R} \circ \mathcal{P} - I)(\mathcal{G}^\dagger(u))\|_{L^2(U)}^2\,d\mu(u)\right)^{1/2}.
$$

Suppose $\operatorname{Lip}(\mathcal{R} \circ \mathcal{P}) < \infty$. Then the total error obeys the three-component bound

$$
\left(\int_{\mathcal{X}} \bigl\|\mathcal{G}^\dagger(u) - \mathcal{N}(u)\bigr\|_{L^2(U)}^2\,d\mu(u)\right)^{1/2} \le L_{\mathcal{G}} \operatorname{Lip}(\mathcal{R} \circ \mathcal{P})\, \widehat{\mathcal{E}}_{\mathcal{E}}^{\,\alpha} + \operatorname{Lip}(\mathcal{R})\, \widehat{\mathcal{E}}_{\mathcal{A}} + \widehat{\mathcal{E}}_{\mathcal{R}}.
$$

## Depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Proof depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Sources

- [S. Lanthaler, S. Mishra and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning framework in infinite dimensions*, Trans. Math. Appl. 6(1) (2022), tnac001](https://doi.org/10.1093/imatrm/tnac001), Section 3 (Theorem 3.3 and equations (2.11), (3.1)–(3.4) in arXiv:2102.09618).
