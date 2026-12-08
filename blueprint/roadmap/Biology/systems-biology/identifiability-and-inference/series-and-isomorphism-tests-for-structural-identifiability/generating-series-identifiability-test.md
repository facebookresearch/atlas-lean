# Generating-series identifiability test

This page is about testing the structural identifiability of an analytic, input-affine model through the Fliess generating series of its output with respect to time and inputs. It asks what the series coefficients, which are iterated Lie derivatives at the initial state, tell about the parameter.

**Setting.** Consider the model

$$\dot x(t) = f(x(t),\theta) + \sum_{i=1}^{m} g_i(x(t),\theta)\,u_i(t),\qquad y(t) = h(x(t),\theta),\qquad x(0) = x_0(\theta),$$

with state $x \in \mathbb{R}^n$, input $u \in \mathbb{R}^m$, output $y \in \mathbb{R}^p$, and parameter $\theta$ in an open connected set $\Theta \subseteq \mathbb{R}^q$. The functions $f$, $g_i$, $h$ and $x_0$ are analytic. The model is *structurally globally identifiable* at $\theta$ if $y(\cdot\,;\theta') \equiv y(\cdot\,;\theta)$ for all admissible inputs implies $\theta' = \theta$. A vector $\phi(\theta)$ of quantities determined by the output is an *exhaustive summary* if it carries all the information about $\theta$ contained in $y$. Then global identifiability is equivalent to global injectivity of $\theta \mapsto \phi(\theta)$.

Let $L_F \lambda = \sum_j F_j\,\partial \lambda/\partial x_j$ denote the Lie derivative of a function $\lambda$ along a vector field $F$, where $F_j$ is the $j$-th component of $F$. The coefficients of the Fliess generating series of $y$ with respect to time and inputs are the iterated Lie derivatives

$$h(x_0),\quad L_{f}h(x_0),\quad L_{g_i}h(x_0),\quad L_f L_{g_i} h(x_0),\quad L_{g_j}L_f h(x_0),\ \dots$$

evaluated at $x_0(\theta)$.

**Theorem.** Let the generating-series coefficients be the iterated Lie derivatives above, evaluated at $x_0(\theta)$. These coefficients form an exhaustive summary; if a finite subset of them determines $\theta$ uniquely, the model is globally identifiable.

The test is sufficient but not necessary. No general a priori bound on the number of coefficients is available for nonlinear models, so failure at a given order does not prove non-identifiability.

## Expansion

Two parameter values producing the same output for every input have the same output derivatives of every order at $t=0$. For input-affine models the derivatives of $y$ are polynomial in the input and its derivatives, with coefficients given by iterated Lie derivatives, which is why the generating-series coefficients are output-determined. Conversely, analyticity means the full coefficient sequence determines $y$, so it is an exhaustive summary. The generating-series coefficients are usually simpler expressions in $\theta$ than the output's Taylor coefficients at $t=0$, which is the practical reason to prefer them.

## Sources

- Chis OT, Banga JR, Balsa-Canto E, "Structural identifiability of systems biology models: a critical comparison of methods", PLoS One (2011), Methods: "Generating series approach" (Eq. (9)), <https://doi.org/10.1371/journal.pone.0027755>, PMCID PMC3222653.
