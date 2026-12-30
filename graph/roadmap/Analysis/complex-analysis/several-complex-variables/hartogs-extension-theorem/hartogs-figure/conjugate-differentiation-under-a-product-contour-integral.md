# Conjugate differentiation under a product contour integral

**Lemma.** Let $m,n\ge 1$ be integers. For each $k=1,\ldots,m$, let $C_k\subset\mathbb C$ be a fixed positively oriented circle of positive radius. Write $\Gamma=C_1\times\cdots\times C_m\subset\mathbb C^m$ and $\xi=(\xi_1,\ldots,\xi_m)\in\Gamma$. Let $U\subset\mathbb C^n$ be open, and write $p=(p_1,\ldots,p_n)\in U$ with $p_j=x_j+i y_j$ and $x_j,y_j\in\mathbb R$ for $j=1,\ldots,n$.

Suppose $G:\Gamma\times U\to\mathbb C$ is jointly continuous and that, for each $j=1,\ldots,n$, its real parameter derivatives $\partial G/\partial x_j$ and $\partial G/\partial y_j$ exist and are jointly continuous on $\Gamma\times U$. Define the product contour integral by iteration, with $C_1$ innermost:

$$I(p)=\int_\Gamma G(\xi,p)\,d\xi_1\cdots d\xi_m=\int_{C_m}\cdots\int_{C_1}G(\xi,p)\,d\xi_1\cdots d\xi_m.$$

Then $I:U\to\mathbb C$ is $C^1$ in the real coordinates of $p$. For every $p\in U$ and $j=1,\ldots,n$,

$$\frac{\partial I}{\partial\overline{p_j}}(p)=\int_\Gamma\frac{\partial G}{\partial\overline{p_j}}(\xi,p)\,d\xi_1\cdots d\xi_m,$$

where $\partial/\partial\overline{p_j}=\tfrac12(\partial/\partial x_j+i\,\partial/\partial y_j)$ acts on the parameter, not on the contour coordinates.

## Depends on

- [Curve Integral circle Path](../../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md): interpret each circle integral using a fixed parametrization.

## Proof

For each $k$, write $a_k$ and $r_k$ for the center and radius of $C_k$. Parametrize $C_k$ by $\gamma_k(t_k)=a_k+r_k e^{it_k}$ for $0\le t_k\le 2\pi$. The factors $\gamma_k'(t_k)$ in the parametrized integral are independent of $p$. On the product of the integration intervals and a closed ball about any point of $U$ lying entirely in $U$, the parametrized integrand and its first real parameter derivatives are continuous. The real Leibniz rule gives each real partial derivative of $I$ by integrating the corresponding derivative of the parametrized integrand. These integrals are continuous in $p$ by joint continuity on the compact product. Taking the indicated linear combination of the two real derivative identities yields the conjugate derivative identity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §0.1, p. 9 (unit-circle parametrization, translated and rescaled here); §1.1, p. 15 (Wirtinger operators), and Proposition 1.1.3, proof around equation (1.1) and the ensuing product-contour discussion, pp. 15–16 (the Cauchy-integral differentiation step abstracted in this lemma).
