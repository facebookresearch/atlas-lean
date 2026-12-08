# Paracontrolled local well-posedness of the 1D KPZ equation

Without appealing to the Cole–Hopf transform, the 1D KPZ equation on $\mathbb{T}^1$ is locally well-posed directly as a paracontrolled PDE driven by a six-component renormalized KPZ enhancement $\mathbb{Y}$, and its solution coincides with the Cole–Hopf solution.

Fix $\alpha \in (1/3, 1/2)$ and let $\mathcal{L} = \partial_t - \partial_x^2$ on $[0, T] \times \mathbb{T}^1$. For mollified space-time white noise $\xi_\varepsilon$ and diverging renormalization constants $c_\varepsilon^{(1)}, c_\varepsilon^{(4)}$, the **six-component KPZ enhancement** $\mathbb{Y} = (Y, Y^{\vee}, Y^{\vee\vee}, Y^{(3)}, Y^{(4)}, \partial_x P \circ \partial_x Y)$ is the stochastic limit in $\mathcal{Y}_{\mathrm{kpz}} \subset \mathcal{L}^\alpha \times \mathcal{L}^{2\alpha} \times \mathcal{L}^{\alpha+1} \times \mathcal{L}^{2\alpha+1} \times \mathcal{L}^{2\alpha+1} \times C \mathcal{C}^{2\alpha-1}$ of the recursively defined trees $\mathcal{L} Y = \xi_\varepsilon$, $\mathcal{L} Y^{\vee} = (\partial_x Y)^2 - c_\varepsilon^{(1)}$, $\mathcal{L} Y^{\vee\vee} = \partial_x Y\,\partial_x Y^{\vee}$, $\mathcal{L} Y^{(3)} = \partial_x Y^{\vee\vee} \circ \partial_x Y + c_\varepsilon^{(4)}/4$, $\mathcal{L} Y^{(4)} = (\partial_x Y^{\vee})^2 - c_\varepsilon^{(4)}$, and $\mathcal{L} P = \partial_x Y$. Notice $c_\varepsilon^{(4)}$ cancels identically on the level of the KPZ equation, leaving only $c_\varepsilon := c_\varepsilon^{(1)}$.

**Theorem (Gubinelli–Perkowski paracontrolled KPZ).**

1. *(Deterministic paracontrolled fixed point.)* For every $\mathbb{Y} \in \mathcal{Y}_{\mathrm{kpz}}$ and initial datum $h_0 = Y(0) + \tilde{h}_0$ with $\tilde{h}_0 \in \mathcal{C}^{2\alpha+1}(\mathbb{T}^1)$ (and more generally $h_0 \in \mathcal{C}^\alpha$ via time-weighted spaces), there exists a unique maximal paracontrolled solution $h$ of $\mathcal{L} h = (\partial_x h)^{\diamond 2} + \xi$ on $[0, T^*)$ of the form

$$
h = Y + Y^{\vee} + 2 Y^{\vee\vee} + h^P, \qquad h^P = h' \prec\!\!\!\prec P + h^\#,
$$

with $h' \in \mathcal{L}^\alpha$ and $h^\# \in \mathcal{L}^{2\alpha + 1}$, depending continuously on $(h_0, \mathbb{Y})$ on $[0, T]$ for every $T < T^*$.
2. *(Global existence and Cole–Hopf coincidence.)* For the Gaussian enhancement of space-time white noise, the regularized solutions of $\mathcal{L} h_\varepsilon = (\partial_x h_\varepsilon)^2 - c_\varepsilon + \xi_\varepsilon$ converge in probability to $h$, which exists globally ($T^* = \infty$) and agrees with the Cole–Hopf solution $h = \log u$.

## Depends on

- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Expansion

Decompose the Gubinelli–Perkowski paracontrolled KPZ proof into four sub-steps:
1. **Six-component stochastic KPZ enhancement:** construct the Gaussian chaos limits $\mathbb{Y} = (Y, Y^{\vee}, Y^{\vee\vee}, Y^{(3)}, Y^{(4)}, \partial_x P \circ \partial_x Y)$ and verify cancellation of $c_\varepsilon^{(4)}$ in the renormalized equation (Gubinelli–Perkowski 2017, Section 4 and Section 9).
2. **Paracontrolled Burgers/KPZ product:** expand $(\partial_x h)^{\diamond 2}$ under $h = Y + Y^{\vee} + 2 Y^{\vee\vee} + h' \prec\!\!\!\prec P + h^\#$ using Bony paraproducts and the GIP commutator to isolate the singular product $2\,\partial_x h^P \circ \partial_x Y$ and close the fixed point in $(h', h^\#) \in \mathcal{L}^\alpha \times \mathcal{L}^{2\alpha+1}$ (Sections 3–4).
3. **Renormalized rough chain rule:** prove that $u = e^h$ solves the multiplicative stochastic heat equation in the paracontrolled sense (Section 4.2).
4. **Global existence and Cole–Hopf identification:** deduce $T^* = \infty$ and exact equality with the Cole–Hopf solution from global positivity of the multiplicative SHE (Section 4 and Section 7).

## Sources

- M. Gubinelli and N. Perkowski, *KPZ Reloaded*, Comm. Math. Phys. 349 (2017), 165–269, Section 4, Definition 4.1 and Theorem 4.2, [Springer](https://doi.org/10.1007/s00220-016-2788-3).
