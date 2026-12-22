# Curves on which the real part vanishes near a zero of finite order

Let $U\subseteq\mathbb C$ be open, and let $f:U\to\mathbb C$ be holomorphic with a zero of order $k\ge1$ at $p$. There are $\varepsilon>0$ and $k$ curves $\gamma_j:(-\varepsilon,\varepsilon)\to U$ of class $C^1$ such that each passes through $p$ at $t=0$ with nonzero velocity there. Their images meet each other only at $p$, and

$$\operatorname{Re} f(\gamma_j(t))=0\qquad(0\le j<k,\ |t|<\varepsilon).$$

The count is of curves parametrized on both sides of zero, not of individual rays. Only the real part is required to vanish along them.

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): holomorphy is on the open set containing the zero.
- [Multiplicity of a root of $f = w$](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): $k$ is the finite multiplicity for $w=0$; a function identically zero near $p$ does not satisfy the hypothesis.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the curve parameter is real, and the velocity is its real derivative with values in the complex plane.

## Proof depends on

- [Local normal form](exists-eq-add-pow-of-analytic-order-at-e.md): since $f(p)=0$, choose a holomorphic coordinate $g$ on a neighborhood of $p$ with $g(p)=0$, $g'(p)\ne0$ and $f=g^k$. For $\theta_j=(2j+1)\pi/(2k)$ the $k$-th power of $t e^{i\theta_j}$ is purely imaginary for every real $t$. The angles are distinct modulo $\pi$, so the corresponding lines meet only at zero.
- [An injective holomorphic map is biholomorphic onto its image](../../../geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): the image of the coordinate neighborhood is open. Choose $\varepsilon>0$ so it contains $|w|<\varepsilon$, and put $\gamma_j(t)=g^{-1}(t e^{i\theta_j})$. The holomorphic inverse gives $C^1$ curves. Applying $g$ to an intersection places it on two distinct lines, hence at $0=g(p)$.
- [Derivative of the inverse of a complex-differentiable bijection](../../cauchy-riemann-equations/derivative-of-inverse-function.md): at $t=0$ the curve has velocity $e^{i\theta_j}/g'(p)$, which is nonzero.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=124), v1.10 (November 5, 2026), §5.1. The curve statement is posed as an exercise in Exercise 5.1.4, printed p. 124. The local power coordinate is Theorem 5.1.3, p. 123.
