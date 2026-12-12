# Boundary regularity in free-boundary Hele-Shaw tumor growth with nutrient diffusion

For the incompressible tumor growth model driven by a diffusing nutrient, the hitting time of the tumor patch is known to be Hölder continuous and Lipschitz at regular free-boundary points. It is open whether the hitting time is Lipschitz at every point, singular points included, as Collins, Jacobs and Kim expect.

**Model.** On $\mathbb{R}^d\times(0,\infty)$, $d\ge 2$, let $\rho$ be the tumor cell density, $p$ the pressure and $n\ge 0$ the nutrient concentration, solving

$$\partial_t\rho-\nabla\cdot(\rho\nabla p)=n\rho,\qquad p(1-\rho)=0,\qquad 0\le\rho\le 1,\qquad \partial_tn-\Delta n=-n\rho,$$

understood as the incompressible limit of the corresponding porous-medium model, with initial data as in Collins, Jacobs and Kim. On the tumor patch the pressure satisfies the complementarity relation $p\ge 0$, $p\,(\Delta p+n)=0$, and the patch expands by Darcy's law. The hitting time is $T(x)=\inf\{t>0:\rho(t,x)=1\}$ (made precise in the source), and the space-time free boundary is $\Gamma=\{(x,T(x)):0<T(x)<\infty\}$.

**Question.** Is $T$ locally Lipschitz on the whole set $\{0<T<\infty\}$, including the singular free-boundary points?

## What would settle it

A proof that $T$ is locally Lipschitz at every point of $\{0<T<\infty\}$ for the stated class of initial data, or initial data in that class for which $T$ fails to be Lipschitz at some singular point.

## Status

Status (as of 2026-12-12): Open problem as posed by Collins, Jacobs and Kim (2025, Section 1, remark after Theorem 1.3 in arXiv:2309.05971v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Collins, Jacobs and Kim prove that $T$ is $C^\alpha$ with $\alpha=\alpha(d)$, that $\{0<T<\infty\}$ splits into an open set $R$ of regular points and a set $\Sigma$ of singular points locally contained in a $C^1$ manifold of dimension $d-1$, that $T$ is Lipschitz on $R$, that the free boundary is locally $C^{1,\alpha}$ in space-time near regular points, and that the graph of $\Sigma$ has locally finite $\mathcal{H}^{d-\alpha}$ measure. They write: "we expect $T$ to be Lipschitz for all points, not just in $R$", and that "accurately capturing the hitting time behavior near singular points appears to be out of reach for the moment". For the case without nutrient diffusion, Jacobs, Kim and Tong proved regularizing dynamics and $C^{1,\alpha}$ regularity of the patch boundary; numerical studies cited there report fingering of the patch. Perthame, Quirós and Vázquez derived Hele-Shaw limits of mechanical tumor models, and Mellet, Perthame and Quirós studied the resulting free boundary problem.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the porous-medium approximations and their incompressible limit $(\rho,p,n)$, the hitting time $T$ through the source's definition, and local Lipschitz continuity on $\{0<T<\infty\}$. The open problem is the proposition `∀ x, 0 < T x → T x < ⊤ → ∃ U ∈ 𝓝 x, LipschitzOn T U` for the stated initial data.

## Sources

- C. Collins, M. Jacobs and I. Kim, *Regularity and nondegeneracy for tumor growth with nutrients*, Archive for Rational Mechanics and Analysis 249 (2025), article 11; Section 1, Theorems 1.2 and 1.3 and the remark following them in arXiv:2309.05971v1. <https://doi.org/10.1007/s00205-024-02081-w>
- M. Jacobs, I. Kim and J. Tong, *Tumor growth with nutrients: regularity and stability*, Communications of the American Mathematical Society 3 (2023), 166–208. <https://doi.org/10.1090/cams/20>
- B. Perthame, F. Quirós and J. L. Vázquez, *The Hele–Shaw asymptotics for mechanical models of tumor growth*, Archive for Rational Mechanics and Analysis 212 (2014), 93–127. <https://doi.org/10.1007/s00205-013-0704-y>
- A. Mellet, B. Perthame and F. Quirós, *A Hele–Shaw problem for tumor growth*, Journal of Functional Analysis 273 (2017), 3061–3093. <https://doi.org/10.1016/j.jfa.2017.08.009>
