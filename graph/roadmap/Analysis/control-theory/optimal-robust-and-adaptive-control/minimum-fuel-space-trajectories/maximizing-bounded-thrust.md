# Pointwise thrust selection by Hamiltonian maximization

Fix an instant, with spacecraft mass $m>0$, exhaust speed $c>0$, primer vector
$p\in\mathbb R^3$ and mass costate $\lambda_m\in\mathbb R$. Let $H_0$ be the part
of the [Hamiltonian](transfer-hamiltonian.md) independent of thrust. Suppose $(T,u)$
maximizes

$$
H(T,u)=H_0+\frac{T}{m}p\cdot u-\lambda_m\frac{T}{c}
$$

over $0\le T\le T_{\max}$ and unit vectors $u\in\mathbb R^3$, with $T_{\max}>0$.

If $T>0$ and $p\ne 0$, the thrust points along $p$. For the
[switching function](primer-switching-function.md) $S=\|p\|/m-\lambda_m/c$,
the magnitude satisfies

$$
S>0\ \Longrightarrow\ T=T_{\max},\qquad
S<0\ \Longrightarrow\ T=0.
$$

## Depends on

- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)
- [Hamiltonian and primer vector for a variable-mass transfer](transfer-hamiltonian.md)
- [Switching function for a variable-mass transfer](primer-switching-function.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §3, p. 5, first paragraph: maximization in direction, the rewritten Hamiltonian and the two strict signs. Only the maximization at fixed state and costates is used here.
- F. Simeoni, L. Casalino, A. Zavoli and G. Colasurdo, [*Indirect Optimization of Satellite Deployment into a Highly Elliptic Orbit*](https://iris.polito.it/retrieve/handle/11583/2497460/56701/2497460.pdf), International Journal of Aerospace Engineering, 2012, article 152683, §3, p. 5, paragraph containing (18)–(19): thrust alignment and the endpoint rule.
