# Weight function of a pluricanonical form on the Berkovich analytification

Let $R$ be a complete discrete valuation ring whose residue field $k$ has characteristic $0$, with fraction field $K$. Let $X$ be a connected smooth $K$-scheme, let $m\ge1$, and let $\omega$ be a nonzero regular $m$-pluricanonical form on $X$.

For an [sncd-model](sncd-model-and-its-berkovich-skeleton.md) $\mathcal X$ of $X$ with special fiber $\mathcal X_k$, the **weight function of $\omega$ on the skeleton** $\operatorname{Sk}(\mathcal X)$ is

$$\operatorname{wt}_{\mathcal X,\omega}(y)=v_y\bigl(\operatorname{div}_{\mathcal X}(\omega)+m(\mathcal X_k)_{\mathrm{red}}\bigr),\qquad y\in\operatorname{Sk}(\mathcal X).$$

The **weight function** of $\omega$ is $\operatorname{wt}_\omega\colon X^{\mathrm{an}}\to\mathbb R\cup\{+\infty\}$,

$$\operatorname{wt}_\omega(x)=\sup_{\mathcal X}\operatorname{wt}_{\mathcal X,\omega}\bigl(\rho_{\mathcal X}(x)\bigr),$$

the supremum over all sncd-models $\mathcal X$ of $X$ with $x\in\widehat{\mathcal X}_\eta$, where $\rho_{\mathcal X}$ is the retraction onto $\operatorname{Sk}(\mathcal X)$. Such models exist for every $x$, by Mustață and Nicaise, 2015, Proposition 4.5.2, p. 388. By Mustață and Nicaise, 2015, Proposition 4.5.3, p. 388, $\operatorname{wt}_{\mathcal X,\omega}(y)$ depends only on the monomial point $y$ and not on the sncd-model with $y\in\operatorname{Sk}(\mathcal X)$, which is how the source writes the supremum.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)

## Proof depends on

None.

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), §4.4.2, p. 386, §4.5.1, Propositions 4.5.2 and 4.5.3 and §4.5.4, pp. 388–389.
