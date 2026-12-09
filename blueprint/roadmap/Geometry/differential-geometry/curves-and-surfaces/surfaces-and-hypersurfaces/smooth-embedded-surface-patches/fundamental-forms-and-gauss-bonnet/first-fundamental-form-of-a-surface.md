# First fundamental form of an embedded surface

The first fundamental form of a smooth embedded surface $S \subset \mathbb{R}^3$ is the induced positive-definite inner product on each tangent plane, given in any regular coordinate patch $X(u, v)$ by the coefficients $E, F, G$ with $EG - F^2 > 0$.

Let $S \subset \mathbb{R}^3$ be a smooth embedded surface. At each point $p \in S$, the **first fundamental form** $I_p : T_p S \times T_p S \to \mathbb{R}$ is the restriction of the standard Euclidean inner product on $\mathbb{R}^3$ to the tangent plane $T_p S$:

$$I_p(w_1, w_2) = \langle w_1, w_2 \rangle_{\mathbb{R}^3} \qquad (w_1, w_2 \in T_p S).$$

In a smooth regular parametrization $X : U \to S$ ($U \subseteq \mathbb{R}^2$ open, $X_u \times X_v \ne 0$ everywhere on $U$), the metric coefficients are the smooth functions

$$E = \langle X_u, X_u \rangle, \qquad F = \langle X_u, X_v \rangle, \qquad G = \langle X_v, X_v \rangle,$$

which satisfy $E > 0$, $G > 0$, and $EG - F^2 = \|X_u \times X_v\|^2 > 0$ at every point of $U$. Arc lengths of curves $\gamma(t) = X(u(t), v(t))$, angles between tangent vectors, and surface area $dA = \sqrt{EG - F^2}\,du\,dv$ are determined entirely by $I$.

## Depends on

- [Tangent plane of a smooth embedded surface](../../tangent-plane-of-an-embedded-surface.md)
- [Reading lengths from a pair of parameters](../length-in-parameters.md)
- [Unsigned area on one patch and across charts](../unsigned-area.md)

## Proof depends on

- [Tangent plane of a smooth embedded surface](../../tangent-plane-of-an-embedded-surface.md)

## Sources

- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §2-5, pp. 92–100.
- A. Pressley, [*Elementary Differential Geometry*](https://doi.org/10.1007/978-1-84882-891-9), 2nd ed., Springer, 2010, Ch. 6, §6.1, pp. 122–128.
