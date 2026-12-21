# Characterization of observational equivalence in nonparametric simultaneous equations

In the [nonparametric simultaneous equations model](nonparametric-simultaneous-equations-model.md), let $(r, f_U) \in \Gamma \times \Phi$ and $\tilde r \in \Gamma$, with reduced form $\tilde h$.

**Theorem.** There is a density $f_{\tilde U} \in \Phi$ such that $(\tilde r, f_{\tilde U})$ is observationally equivalent to $(r, f_U)$ if and only if, for all $(y, x) \in \mathbb{R}^{G+K}$,

$$
s(y, x)'\, A(y, x) = b(y, x)'.
$$

The source proves this by considering the function

$$
f_{\tilde U \mid X = x}(\tilde u) = f_U\bigl(r(\tilde h(x, \tilde u), x)\bigr)\, \Bigl|\frac{\partial r}{\partial y}\bigl(\tilde h(x, \tilde u), x\bigr)\Bigr|\, \Bigl|\frac{\partial \tilde r}{\partial y}\bigl(\tilde h(x, \tilde u), x\bigr)\Bigr|^{-1},
$$

the density of $\tilde U = \tilde r(Y, X)$ given $X = x$ under $(r, f_U)$ (its equation (3.5)). Observational equivalence holds for some $f_{\tilde U} \in \Phi$ exactly when this function does not depend on $x$, and then $f_{\tilde U}$ is that function (its equation (3.4)); since it is positive and continuously differentiable and $\mathbb{R}^K$ is connected, independence of $x$ is equivalent to $\partial \log f_{\tilde U \mid X = x}(\tilde u)/\partial x = 0$ for all $(x, \tilde u)$ (its Theorem 3.1); and expanding this derivative by the chain rule, with

$$
\partial \tilde h/\partial \tilde u = (\partial \tilde r/\partial y)^{-1}
$$

and

$$
\partial \tilde h/\partial x = -(\partial \tilde r/\partial y)^{-1} \partial \tilde r/\partial x,
$$

and substituting $y = \tilde h(x, \tilde u)$, gives the displayed condition (its equations (3.6)–(3.8) and Theorem 3.2).

## Depends on

- [Nonparametric simultaneous equations model](nonparametric-simultaneous-equations-model.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the conditional density of $\tilde U$ given $X = x$, from the one-to-one map $\tilde u \mapsto r(\tilde h(x, \tilde u), x)$.
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): differentiability of $\tilde h$ and the formulas for $\partial \tilde h/\partial \tilde u$ and $\partial \tilde h/\partial x$, from the identity $\tilde u = \tilde r(\tilde h(x, \tilde u), x)$ with $\partial \tilde r/\partial y$ invertible.

## Sources

- R. L. Matzkin, "Identification in nonparametric simultaneous equations models", *Econometrica* 76(5):945–978, 2008, <https://doi.org/10.3982/ECTA5940>: Section 3, equations (3.1)–(3.8), Theorems 3.1–3.2, and the argument following Theorem 3.2.
