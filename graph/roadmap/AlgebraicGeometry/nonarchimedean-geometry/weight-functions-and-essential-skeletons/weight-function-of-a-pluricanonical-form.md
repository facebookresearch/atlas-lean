# Weight function of a pluricanonical form on the Berkovich analytification

Let $R$ be a complete discrete valuation ring with residue field $k$ and fraction field $K$. Let $X$ be a connected smooth $K$-scheme, let $m\ge1$, and let $\omega$ be a nonzero rational $m$-pluricanonical form on $X$, with divisor $\operatorname{div}_{\mathcal X}(\omega)$ on a regular $R$-model $\mathcal X$ as for the [weight at a divisorial point](weight-of-a-pluricanonical-form-at-a-divisorial-point.md).

For an [sncd-model](sncd-model-and-its-berkovich-skeleton.md) $\mathcal X$ of $X$, the **weight function of $\omega$ on the skeleton** $\operatorname{Sk}(\mathcal X)$ is

$$\operatorname{wt}_{\mathcal X,\omega}(y)=v_y\bigl(\operatorname{div}_{\mathcal X}(\omega)+m(\mathcal X_k)_{\mathrm{red}}\bigr),\qquad y\in\operatorname{Sk}(\mathcal X).$$

When $k$ has characteristic $0$ and $\omega$ is regular, the **weight function** of $\omega$ is $\operatorname{wt}_\omega\colon X^{\mathrm{an}}\to\mathbb R\cup\{+\infty\}$,

$$\operatorname{wt}_\omega(x)=\sup_{\mathcal X}\operatorname{wt}_{\mathcal X,\omega}\bigl(\rho_{\mathcal X}(x)\bigr),$$

the supremum over all sncd-models $\mathcal X$ of $X$ with $x\in\widehat{\mathcal X}_\eta$, where $\rho_{\mathcal X}$ is the retraction onto $\operatorname{Sk}(\mathcal X)$.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)
- [Weight of a pluricanonical form at a divisorial point](weight-of-a-pluricanonical-form-at-a-divisorial-point.md)

## Proof depends on

None.

## Expansion

- Prove that, when $k$ has characteristic $0$, $X$ has a smooth compactification $\overline X$ such that every proper $R$-model $\mathcal Y$ of $\overline X$ is dominated by a proper sncd-model $\mathcal Y'$ of $\overline X$ through a morphism that is an isomorphism over the open subscheme of $\mathcal Y$ where $\mathcal Y$ is regular and $\mathcal Y_k$ is a divisor with strict normal crossings (stated without proof in Mustață and Nicaise, 2015, §4.5.1, p. 388).
- Prove that, when $k$ has characteristic $0$, for every $x\in X^{\mathrm{an}}$ there is an sncd-model $\mathcal X$ of $X$ with $x\in\widehat{\mathcal X}_\eta$ (Mustață and Nicaise, 2015, Proposition 4.5.2 and its proof, p. 388, under the property above).

## Remarks

The value $\operatorname{wt}_{\mathcal X,\omega}(y)$ depends only on the monomial point $y$, not on the sncd-model with $y\in\operatorname{Sk}(\mathcal X)$ (Mustață and Nicaise, 2015, Proposition 4.5.3, p. 388, under the property above); the source writes the supremum with that model-free function.

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), §§4.4.1–4.4.2, p. 386, and §§4.5.1–4.5.4, pp. 388–389.
