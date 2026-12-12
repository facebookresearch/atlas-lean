# Ni-Tang theorem on existence and nonexistence of Turing patterns in the Lengyel-Epstein CIMA reaction system

For the Lengyel–Epstein model of the CIMA reaction, positive steady states obey explicit a priori bounds and are constant when the diffusion ratio $d$ is below $C(a)\mu_1$; under hypothesis (H), nonconstant Turing patterns exist when $d$ is large.

Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with smooth boundary, let $0 = \mu_0 < \mu_1 < \mu_2 < \dots$ be the distinct Neumann eigenvalues of $-\Delta$ with multiplicities $m_k$, and let $a, b, c > 0$. Steady states solve $\Delta u + a - u - \tfrac{4uv}{1+u^2} = 0$, $c\Delta v + b\left(u - \tfrac{uv}{1+u^2}\right) = 0$ in $\Omega$ with $\partial_\nu u = \partial_\nu v = 0$; dividing the second equation by $b$ gives the diffusion ratio $d = c/b$. The constant positive steady state is $u^* = a/5$, $v^* = 1 + (a/5)^2$; set $\theta = (3a^2 - 125)/(25 + a^2)$, the derivative of the first reaction term in $u$ at $(u^*, v^*)$. Hypothesis (H) of the source requires in particular $\theta > 0$ and stability of $(u^*, v^*)$ for the kinetics without diffusion; since the kinetic Jacobian there has determinant $5bu^*/(1 + u^{*2}) > 0$, the latter means $b > (3a^2 - 125)/(5a)$.

**Theorem (Ni–Tang 2005).** Under the hypotheses above: (i) every positive steady state satisfies $0 < u < a$ and $1 < v < 1 + a^2$; (ii) there is $C(a) > 0$, depending only on $a$, such that if $d < C(a)\mu_1$ every positive steady state is constant, so for fixed $a$ and $d$ this holds once $\mu_1 > d/C(a)$; (iii) if (H) holds and

$$
\mu_1 < \theta < \mu_2 \quad \text{with } m_1 \text{ odd},
$$

then there is $d_0 > 0$ such that for every $d > d_0$ the problem has a nonconstant positive steady state. Part (iii) is proved by a Leray–Schauder degree computation: as $d \to \infty$ the band of unstable modes of the linearization at $(u^*, v^*)$ approaches $(0, \theta)$, which under the window condition contains exactly the eigenvalue $\mu_1$, and its odd multiplicity changes the index of the constant solution.

## Depends on

None.

## Proof depends on

- [Fredholm alternative for second-order linear elliptic boundary-value problems](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/fredholm-alternative-for-elliptic-bvp.md)
- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Maximum-principle a priori bounds for positive steady states
2. Energy estimate excluding nonconstant steady states when the diffusion ratio is small compared with the first Neumann eigenvalue
3. Leray–Schauder degree of the constant state under (H) and the eigenvalue window, giving Turing patterns for large diffusion ratio

## Sources

- [W.-M. Ni and M. Tang, *Turing patterns in the Lengyel-Epstein system for the CIMA reaction*, Trans. Amer. Math. Soc. 357 (2005), 3953-3969](https://doi.org/10.1090/S0002-9947-05-04010-9)
