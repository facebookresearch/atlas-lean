# Distributional total variation and the space $\mathrm{BV}(\Omega)$

Let $d \ge 1$ and let $\Omega \subseteq \mathbb{R}^d$ be a nonempty open set. For $u \in L^1(\Omega)$, the **(isotropic) total variation** of $u$ on $\Omega$ is

$$
\operatorname{TV}(u; \Omega) := \sup \left\{ \int_\Omega u(x)\, \operatorname{div} \varphi(x)\, dx : \varphi \in C_c^1(\Omega; \mathbb{R}^d),\ \|\varphi\|_{L^\infty(\Omega; \mathbb{R}^d)} \le 1 \right\} \in [0, \infty],
$$

where $\operatorname{div} \varphi = \sum_{i=1}^d \partial \varphi_i / \partial x_i$ is the divergence of $\varphi$ and $\|\varphi\|_{L^\infty(\Omega; \mathbb{R}^d)} = \sup_{x \in \Omega} |\varphi(x)|_2$ uses the Euclidean norm on $\mathbb{R}^d$. A function $u \in L^1(\Omega)$ has **bounded variation** on $\Omega$, written $u \in \mathrm{BV}(\Omega)$, if $\operatorname{TV}(u; \Omega) < \infty$.

## Sources

- L. C. Evans and R. F. Gariepy, [*Measure Theory and Fine Properties of Functions*](https://doi.org/10.1201/b18333), rev. ed., CRC Press, 2015: Section 5.1.
- L. Ambrosio, N. Fusco, and D. Pallara, [*Functions of Bounded Variation and Free Discontinuity Problems*](https://global.oup.com/academic/product/functions-of-bounded-variation-and-free-discontinuity-problems-9780198502456), Oxford University Press, 2000: Section 3.1.
