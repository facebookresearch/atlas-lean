# Nonparametric simultaneous equations model

The model is

$$
U = r(Y, X),
$$

with $G$ observable endogenous variables $Y$, $K$ observable exogenous variables $X$ and $G$ unobservables $U$, where $U$ is independent of $X$, $U$ has a density $f_U$ on $\mathbb{R}^G$, and $X$ has a known continuous density $f_X$ on $\mathbb{R}^K$ whose support is $\mathbb{R}^K$.

Precisely, model membership is a predicate on a supplied probability measure $P$ on a measurable space $\Omega$, measurable maps $Y:\Omega\to\mathbb{R}^G$, $X:\Omega\to\mathbb{R}^K$ and $U:\Omega\to\mathbb{R}^G$, a supplied known density $f_X$, and a supplied true pair $(r,f_U)\in\Gamma\times\Phi$. The model equation holds at every $\omega\in\Omega$. Densities are measurable, nonnegative and normalized to have integral one with respect to Lebesgue measure. The pushforward laws of $U$ and $X$ under $P$ are the measures with densities $f_U$ and $f_X$, respectively. The exogenous density is also required to be strictly positive everywhere, making explicit the positivity used below for cancellation; continuous full support alone does not imply this pointwise positivity. Finite real coordinates represent $\mathbb{R}^n$, and product coordinates represent $\mathbb{R}^{G+K}$ and $\mathbb{R}^{K+G}$.

- $\Gamma$ is the set of functions $\tilde r : \mathbb{R}^{G+K} \to \mathbb{R}^G$ such that (i) $\tilde r$ is twice continuously differentiable; (ii) for each $x \in \mathbb{R}^K$, $\tilde r(\cdot, x) : \mathbb{R}^G \to \mathbb{R}^G$ is one-to-one and onto; and (iii) the Jacobian determinant $|\partial \tilde r(y, x)/\partial y|$ is strictly positive at every $(y, x)$, a normalization. Here the normalization means that the signed determinant is positive, fixing orientation. The _reduced form_ of $\tilde r$ is the function $\tilde h : \mathbb{R}^{K+G} \to \mathbb{R}^G$ that assigns to $(x, u)$ the unique $y$ with $u = \tilde r(y, x)$, which exists by (ii).
- $\Phi$ is the set of densities $f_{\tilde U}$ on $\mathbb{R}^G$ that are continuously differentiable and positive everywhere, so that their support is $\mathbb{R}^G$.
- A pair $(\tilde r, f_{\tilde U}) \in \Gamma \times \Phi$ _generates_ the density

  $$
  f_{Y,X}(y, x; \tilde r, f_{\tilde U}) = f_{\tilde U}(\tilde r(y, x))\, \Bigl|\frac{\partial \tilde r(y, x)}{\partial y}\Bigr|\, f_X(x), \qquad (y, x) \in \mathbb{R}^{G+K},
  $$

  of the observable variables. For the supplied true pair $(r,f_U)$, the model also requires that the pushforward law of $(Y,X)$ under $P$ is the measure with this generated density. Two pairs $(\tilde r, f_{\tilde U})$ and $(r, f_U)$ in $\Gamma \times \Phi$ are _observationally equivalent_ if they generate the same density at every $(y, x)$; since $f_X > 0$, this means

  $$
  f_U(r(y, x))\, \Bigl|\frac{\partial r(y, x)}{\partial y}\Bigr| = f_{\tilde U}(\tilde r(y, x))\, \Bigl|\frac{\partial \tilde r(y, x)}{\partial y}\Bigr| \quad \text{for all } (y, x).
  $$

  The pair $(r, f_U)$ is _identified_ in $\Gamma \times \Phi$ if no other pair in $\Gamma \times \Phi$ is observationally equivalent to it.

- For $r, \tilde r \in \Gamma$ and $f_U \in \Phi$ define, at each $(y, x)$, the $G \times K$ matrix $A$, the $K$-vector $b$ and the $G$-vector $s$ by

  $$
  A = \frac{\partial r}{\partial x} - \frac{\partial r}{\partial y}\Bigl(\frac{\partial \tilde r}{\partial y}\Bigr)^{-1}\frac{\partial \tilde r}{\partial x}, \qquad
  s = \frac{\partial \log f_U(u)}{\partial u}\Big|_{u = r(y, x)},
  $$

  $$
  b' = -\Bigl(\frac{\partial}{\partial x}\log\Bigl|\frac{\partial r}{\partial y}\Bigr| - \frac{\partial}{\partial x}\log\Bigl|\frac{\partial \tilde r}{\partial y}\Bigr|\Bigr)' + \Bigl(\frac{\partial}{\partial y}\log\Bigl|\frac{\partial r}{\partial y}\Bigr| - \frac{\partial}{\partial y}\log\Bigl|\frac{\partial \tilde r}{\partial y}\Bigr|\Bigr)'\Bigl(\frac{\partial \tilde r}{\partial y}\Bigr)^{-1}\frac{\partial \tilde r}{\partial x},
  $$

  all functions evaluated at $(y, x)$; $\partial \tilde r/\partial y$ is invertible by (iii), and $\log f_U$ is defined because $f_U > 0$.

The source defines observational equivalence by equality of the distribution functions of $(Y, X)$ that the two pairs generate (its Definition 3.1) and states the displayed equality of densities, its equation (3.1), as the resulting condition; this page takes the equality of the generated densities as the definition.

## Expansion

Statement prerequisites:

None: the definition uses only standard probability and multivariable-calculus notation (densities, independence, Jacobian matrices and determinants).

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- R. L. Matzkin, "Identification in nonparametric simultaneous equations models", *Econometrica* 76(5):945–978, 2008, <https://doi.org/10.3982/ECTA5940>: Section 2, equations (2.1)–(2.3), the definitions of $\Gamma$ and $\Phi$ and the generated density; Section 3, Definitions 3.1–3.2, equation (3.1), and the definitions of $A$, $b$ and $s$ before Theorem 3.1.
