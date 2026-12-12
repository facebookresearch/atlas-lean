# Gel'fand–Dikii polynomials and the formal KdV hierarchy

The formal Korteweg–de Vries (KdV) hierarchy is the commuting sequence of evolutionary differential equations $\partial_{t_k} u = \partial_{t_0} R_{k+1}[u]$ ($k \ge 0$) on a formal series $u(t_0, t_1, \dots; \hbar)$ governed by the Gel'fand–Dikii differential polynomials $R_k[u]$.

Let $\partial_x := \partial_{t_0}$. The **Gel'fand–Dikii differential polynomials** $R_k[u] \in \mathbb{Q}[\hbar^2][u, u_x, u_{xx}, \dots]$ ($k \ge 0$) are uniquely defined by the initial value $R_0[u] = 1$, vanishing constant term $R_k[0] = 0$ for $k \ge 1$, and the Lenard–Magri recursion

$$\partial_x R_{k+1}[u] = \frac{1}{2k + 1} \left( \frac{\hbar^2}{4} \partial_x^3 + 2 u \partial_x + u_x \right) R_k[u] \qquad (k \ge 0).$$

The first four polynomials are

$$R_0[u] = 1, \qquad R_1[u] = u, \qquad R_2[u] = \frac{1}{2} u^2 + \frac{\hbar^2}{12} u_{xx}, \qquad R_3[u] = \frac{1}{6} u^3 + \frac{\hbar^2}{12}\left(u u_{xx} + \frac{1}{2} u_x^2\right) + \frac{\hbar^4}{240} u_{xxxx}.$$

A formal series $Z(\mathbf{t}; \hbar) = \exp(F(\mathbf{t}; \hbar))$ is a **KdV $\tau$-function** if $u = \hbar^2 \partial_x^2 \log Z$ satisfies the **KdV hierarchy**

$$\frac{\partial u}{\partial t_k} = \partial_x R_{k+1}[u] \qquad (k \ge 0).$$

For $k = 0$ this is the identity $\partial_{t_0} u = u_x$; for $k = 1$ it is the formal KdV equation $\partial_{t_1} u = u u_x + \frac{\hbar^2}{12} u_{xxx}$ (reducing to the Burgers flow $\partial_{t_1} u_0 = u_0 u_{0,x}$ at $\hbar = 0$). This formal algebraic system governs generating functions of intersection numbers on $\overline{\mathcal{M}}_{g,n}$.

## Depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Proof depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Sources

- I. M. Gel'fand and L. A. Dikii, *Asymptotic behaviour of the resolvent of Sturm–Liouville equations and the algebra of the Korteweg–de Vries equations*, Russian Math. Surveys 30 (1975), no. 5, §2–§3, pp. 77–113, [https://doi.org/10.1070/RM1975v030n05ABEH001522](https://doi.org/10.1070/RM1975v030n05ABEH001522).
- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.40)–(2.48), pp. 256–260, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- M. Mulase, *Algebraic theory of the KP equations*, in *Perspectives in Mathematical Physics*, International Press, 1994, §2, pp. 151–217.
