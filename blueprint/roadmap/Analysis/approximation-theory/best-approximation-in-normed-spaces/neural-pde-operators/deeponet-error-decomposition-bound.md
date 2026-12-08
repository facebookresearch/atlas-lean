# DeepONet three-component error decomposition bound

For an $\alpha$-Hölder continuous target operator $\mathcal{G}^\dagger : \mathcal{X} \to \mathcal{Y}$ and any DeepONet $\mathcal{N} = \mathcal{R} \circ \mathcal{A} \circ \mathcal{E}$, the Bochner $L^2(\mu)$ approximation error is bounded by a weighted sum of encoding error, finite-dimensional branch approximation error, and trunk reconstruction error.

Let $\mathcal{X}$ and $\mathcal{Y}$ be Banach spaces, let $\mu$ be a Borel probability measure on $\mathcal{X}$, and let $\mathcal{G}^\dagger : \mathcal{X} \to \mathcal{Y}$ be $\alpha$-Hölder continuous ($\alpha \in (0, 1]$) with constant $L_{\mathcal{G}} > 0$:

$$
\bigl\|\mathcal{G}^\dagger(u) - \mathcal{G}^\dagger(u')\bigr\|_{\mathcal{Y}} \le L_{\mathcal{G}}\, \|u - u'\|_{\mathcal{X}}^\alpha \qquad \text{for all } u, u' \in \mathcal{X}.
$$

Let $\mathcal{N} = \mathcal{R} \circ \mathcal{A} \circ \mathcal{E}$ be a DeepONet with encoder $\mathcal{E} : \mathcal{X} \to \mathbb{R}^m$, branch network $\mathcal{A} : \mathbb{R}^m \to \mathbb{R}^p$, and Lipschitz reconstructor $\mathcal{R} : \mathbb{R}^p \to \mathcal{Y}$ of Lipschitz constant $\operatorname{Lip}(\mathcal{R}) < \infty$. Choose any measurable decoder $\mathcal{D} : \mathbb{R}^m \to \mathcal{X}$ and any measurable projection $\mathcal{P} : \mathcal{Y} \to \mathbb{R}^p$, and define the three component errors:

$$
\widehat{\mathcal{E}}_{\mathcal{E}} = \left(\int_{\mathcal{X}} \|\mathcal{D} \circ \mathcal{E}(u) - u\|_{\mathcal{X}}^{2\alpha}\,d\mu(u)\right)^{1/2},
$$

$$
\widehat{\mathcal{E}}_{\mathcal{A}} = \left(\int_{\mathcal{X}} \|\mathcal{A}(\mathcal{E}(u)) - (\mathcal{P} \circ \mathcal{G}^\dagger \circ \mathcal{D})(\mathcal{E}(u))\|_{\ell^2(\mathbb{R}^p)}^2\,d\mu(u)\right)^{1/2},
$$

$$
\widehat{\mathcal{E}}_{\mathcal{R}} = \left(\int_{\mathcal{X}} \|(\mathcal{R} \circ \mathcal{P} - I)(\mathcal{G}^\dagger(u))\|_{\mathcal{Y}}^2\,d\mu(u)\right)^{1/2}.
$$

Suppose $\operatorname{Lip}(\mathcal{R} \circ \mathcal{P}) < \infty$. Then the total Bochner $L^2(\mu; \mathcal{Y})$ error obeys the three-component bound

$$
\operatorname{Err}_{L^2(\mu)}(\mathcal{N}) \le L_{\mathcal{G}} \operatorname{Lip}(\mathcal{R} \circ \mathcal{P})\, \widehat{\mathcal{E}}_{\mathcal{E}} + \operatorname{Lip}(\mathcal{R})\, \widehat{\mathcal{E}}_{\mathcal{A}} + \widehat{\mathcal{E}}_{\mathcal{R}},
$$

and by Jensen's inequality (since $\alpha \in (0, 1]$),

$$
\widehat{\mathcal{E}}_{\mathcal{E}} \le \left(\int_{\mathcal{X}} \|\mathcal{D} \circ \mathcal{E}(u) - u\|_{\mathcal{X}}^2\,d\mu(u)\right)^{\alpha/2}.
$$

## Depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Proof depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Sources

- [S. Lanthaler, S. Mishra and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning framework in infinite dimensions*, Trans. Math. Appl. 6(1) (2022), tnac001](https://doi.org/10.1093/imatrm/tnac001), Section 3, Theorem 3.2.
