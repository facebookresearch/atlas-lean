# Distributional total variation and the space $\mathrm{BV}(\Omega)$

The distributional total variation of an integrable function $u \in L^1(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^d$ is the total mass of its distributional gradient measure $D u$, defining the Banach space $\mathrm{BV}(\Omega)$ that allows sharp jump discontinuities.

Let $d \ge 1$ and let $\Omega \subseteq \mathbb{R}^d$ be a nonempty open set. For $u \in L^1(\Omega)$, the **(isotropic) total variation** of $u$ on $\Omega$ is

$$
\operatorname{TV}(u; \Omega) := \sup \left\{ \int_\Omega u(x)\, \operatorname{div} \varphi(x)\, dx : \varphi \in C_c^1(\Omega; \mathbb{R}^d),\ \|\varphi\|_{L^\infty(\Omega; \mathbb{R}^d)} \le 1 \right\} \in [0, \infty],
$$

where $\|\varphi\|_{L^\infty(\Omega; \mathbb{R}^d)} = \sup_{x \in \Omega} |\varphi(x)|_2$ uses the Euclidean norm on $\mathbb{R}^d$. A function $u \in L^1(\Omega)$ has **bounded variation** on $\Omega$, written $u \in \mathrm{BV}(\Omega)$, if $\operatorname{TV}(u; \Omega) < \infty$. By the Riesz representation theorem, $u \in \mathrm{BV}(\Omega)$ if and only if its distributional gradient $D u$ is a finite $\mathbb{R}^d$-valued Radon measure on $\Omega$, in which case $\operatorname{TV}(u; \Omega) = |D u|(\Omega)$. Equipped with the norm $\|u\|_{\mathrm{BV}(\Omega)} := \|u\|_{L^1(\Omega)} + \operatorname{TV}(u; \Omega)$, $\mathrm{BV}(\Omega)$ is a Banach space containing $W^{1,1}(\Omega)$ (with $\operatorname{TV}(u; \Omega) = \int_\Omega |\nabla u|\, dx$ for $u \in W^{1,1}(\Omega)$) as well as indicator functions of sets of finite perimeter.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. C. Evans and R. F. Gariepy, [*Measure Theory and Fine Properties of Functions*](https://doi.org/10.1201/b18333), rev. ed., CRC Press, 2015: Section 5.1.
- L. Ambrosio, N. Fusco, and D. Pallara, [*Functions of Bounded Variation and Free Discontinuity Problems*](https://global.oup.com/academic/product/functions-of-bounded-variation-and-free-discontinuity-problems-9780198502456), Oxford University Press, 2000: Section 3.1.
