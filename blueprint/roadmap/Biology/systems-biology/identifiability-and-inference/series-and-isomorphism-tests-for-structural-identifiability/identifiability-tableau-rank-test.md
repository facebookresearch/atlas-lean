# Identifiability-tableau rank test

This page is about a local test of structural identifiability for an analytic, input-affine model. The test is read from the Jacobian of finitely many generating-series coefficients of the output with respect to the parameters, arranged as the identifiability tableau.

**Setting.** Consider the model

$$\dot x(t) = f(x(t),\theta) + \sum_{i=1}^{m} g_i(x(t),\theta)\,u_i(t),\qquad y(t) = h(x(t),\theta),\qquad x(0) = x_0(\theta),$$

with state $x \in \mathbb{R}^n$, input $u \in \mathbb{R}^m$, output $y \in \mathbb{R}^p$, and parameter $\theta$ in an open connected set $\Theta \subseteq \mathbb{R}^q$, so $q$ is the number of parameters. The functions $f$, $g_i$, $h$ and $x_0$ are analytic. The model is *locally identifiable* at $\theta$ if $y(\cdot\,;\theta') \equiv y(\cdot\,;\theta)$ for all admissible inputs implies $\theta' = \theta$ for $\theta'$ in some neighbourhood of $\theta$.

Let $L_F \lambda = \sum_j F_j\,\partial \lambda/\partial x_j$ denote the Lie derivative of a function $\lambda$ along a vector field $F$, where $F_j$ is the $j$-th component of $F$. The coefficients of the Fliess generating series of $y$ with respect to time and inputs are the iterated Lie derivatives

$$h(x_0),\quad L_{f}h(x_0),\quad L_{g_i}h(x_0),\quad L_f L_{g_i} h(x_0),\quad L_{g_j}L_f h(x_0),\ \dots$$

evaluated at $x_0(\theta)$. For a finite set $c_1(\theta),\dots,c_N(\theta)$ of these coefficients, the Jacobian with respect to $\theta$ is the $N \times q$ matrix $J(\theta)$ with entries $\partial c_r/\partial \theta_s$. The *identifiability tableau* is a table with one column per parameter and one row per non-zero coefficient, which marks the non-zero entries of this Jacobian.

**Theorem.** A rank test on the Jacobian of a finite set of coefficients with respect to $\theta$ (the *identifiability tableau*) gives local identifiability when the rank equals $q$.

## Expansion

Arranging the nonzero partial derivatives of the generating-series coefficients in a tableau exposes columns (parameters) that never appear, and it suggests an order in which to solve for the parameters one block at a time.

## Sources

- Chis OT, Banga JR, Balsa-Canto E, "Structural identifiability of systems biology models: a critical comparison of methods", PLoS One (2011), Methods: "Identifiability tableaus", <https://doi.org/10.1371/journal.pone.0027755>, PMCID PMC3222653.
