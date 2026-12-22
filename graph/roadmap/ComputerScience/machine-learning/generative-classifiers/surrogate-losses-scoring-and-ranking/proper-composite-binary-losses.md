# Reid-Williamson structure of proper composite losses

On the open interval of probabilities, a binary loss composed with an invertible link is proper composite exactly when its partial losses satisfy derivative equations with a nonnegative weight function, which with the link determines the loss and its convexity.

**Theorem (Reid–Williamson).** Let $\ell=(\ell_{-1},\ell_1)$ be a binary loss on predictions $v\in V=\psi((0,1))\subseteq\mathbb R$, where $\psi:(0,1)\to V$ is an invertible link, differentiable with $\psi'>0$. Write $\lambda_{\pm1}=\ell_{\pm1}\circ\psi$ and assume $\lambda_{\pm1}$ are differentiable on $(0,1)$. Call $\ell$ proper composite on $(0,1)$ if

$$
\eta\lambda_1(\eta)+(1-\eta)\lambda_{-1}(\eta)\le\eta\lambda_1(q)+(1-\eta)\lambda_{-1}(q)\qquad\text{for all }\eta,q\in(0,1).
$$

1. $\ell$ is proper composite on $(0,1)$ iff there is a weight function $w\ge0$ on $(0,1)$ with

$$
\lambda_1'(\eta)=-(1-\eta)\,w(\eta),\qquad\lambda_{-1}'(\eta)=\eta\,w(\eta)\qquad(0<\eta<1),
$$

in which case $w=-\underline L''$ in the distributional sense, where $\underline L(\eta)=\eta\lambda_1(\eta)+(1-\eta)\lambda_{-1}(\eta)$, and $\ell$ is determined by $(w,\psi)$ up to an additive constant in each partial loss (such constants do not affect properness).
2. If moreover $w>0$ and $w,\psi$ are continuously differentiable on $(0,1)$ ($\psi$ twice), then $\ell$ is convex in $v$ on $V$ iff, for all $\eta\in(0,1)$,

$$
-\frac{1}{\eta}\le\frac{w'(\eta)}{w(\eta)}-\frac{\psi''(\eta)}{\psi'(\eta)}\le\frac{1}{1-\eta}.
$$

Properness at the endpoints $\eta,q\in\{0,1\}$ concerns predictions outside $V$ and depends on how the partial losses are extended there (for example by their one-sided limits); the source treats it separately and it is not part of this statement.

## Expansion

For fixed $\eta$, the conditional risk $q\mapsto\eta\lambda_1(q)+(1-\eta)\lambda_{-1}(q)$ has derivative $\eta\lambda_1'(q)+(1-\eta)\lambda_{-1}'(q)$; properness on $(0,1)$ means $q=\eta$ is a global minimizer for every $\eta$. The derivative equations make this derivative equal to $-\eta(1-q)w(q)+(1-\eta)q\,w(q)=(q-\eta)w(q)$, which is nonpositive for $q<\eta$ and nonnegative for $q>\eta$ exactly when $w\ge0$, so $q=\eta$ is a minimizer; conversely, stationarity at $q=\eta$ for all $\eta$ forces the equations for some $w$, and minimality forces $w\ge0$. Integrate to recover the partial losses. For convexity, compute $\frac{d^2}{dv^2}\ell_{\pm1}(v)$ through $v=\psi(\eta)$ and require nonnegativity.

## Depends on

- [Convex representation of proper scoring rules (negated losses)](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-proper-iff-exists-convex-on-subgradie-2.md)

## Proof depends on

- [Convex representation of proper scoring rules (negated losses)](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-proper-iff-exists-convex-on-subgradie-2.md)

## Sources

- M. D. Reid and R. C. Williamson, *Composite binary losses*, Journal of Machine Learning Research 11 (2010), Sections 3–6 (characterization, weight function and convexity). [https://jmlr.org/papers/v11/reid10a.html](https://jmlr.org/papers/v11/reid10a.html)
