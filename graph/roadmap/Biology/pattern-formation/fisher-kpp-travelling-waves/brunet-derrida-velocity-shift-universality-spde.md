# Universality of the Brunet-Derrida velocity shift for noisy Fisher-KPP SPDEs

For Fisher–KPP equations perturbed by small Fisher–Wright-type white noise, it is open whether the third-order front-speed expansion conjectured by Brunet, Derrida, Mueller and Munier holds for every model in the class of Mueller, Mytnik and Quastel, who proved the second-order Brunet–Derrida shift.

**Equation.** For $\varepsilon\in(0,1)$ consider, on $[0,\infty)\times\mathbb{R}$,

$$\partial_tu=\partial_x^2u+f(u)+\varepsilon\,\sigma(u)\,\dot W,\qquad u(0,\cdot)=\mathbf{1}_{(-\infty,0]},$$

where $\dot W$ is space-time white noise and $(f,\sigma)$ together with the initial data belong to the class of Mueller, Mytnik and Quastel, their conditions (1.1)–(1.8) in arXiv:0902.3423v1: KPP conditions on $f$ normalized to $f'(0)=1$, the noise conditions on $\sigma^2$, and weak uniqueness. Examples are $f(u)=u(1-u)$ with $\sigma(u)=\sqrt{u(1-u)}$ or $\sigma(u)=\sqrt u$. With $R_t=\sup\{x:u(t,x)>0\}$, define the lower and upper front speeds $\underline{v}_\varepsilon=\liminf_{t\to\infty}R_t/t$ and $\overline{v}_\varepsilon=\limsup_{t\to\infty}R_t/t$ as in their (1.30)–(1.31); $v_0=2$ is the deterministic minimal speed. Write $L_\varepsilon=|\log\varepsilon^2|$.

**Question.** Does every model in the class satisfy, for both $v_\varepsilon=\underline{v}_\varepsilon$ and $v_\varepsilon=\overline{v}_\varepsilon$,

$$v_\varepsilon=2-\frac{\pi^2}{L_\varepsilon^2}+\frac{6\pi^2\log L_\varepsilon}{L_\varepsilon^3}+O\bigl(L_\varepsilon^{-3}\bigr)\qquad(\varepsilon\to 0)?$$

## What would settle it

A proof of the displayed expansion for both speeds and the whole class, or a model in the class whose lower or upper speed has a different coefficient of $\log L_\varepsilon/L_\varepsilon^3$.

## Status

Status (as of 2026-12-12): Open problem as posed by Mueller, Mytnik and Quastel (2011, Section 1, conjecture (1.28) of Brunet, Derrida, Mueller and Munier). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Mueller, Mytnik and Quastel prove the Brunet–Derrida conjecture in the form $\underline{v}_\varepsilon,\overline{v}_\varepsilon=2-\pi^2L_\varepsilon^{-2}+O\bigl((\log|\log\varepsilon|)|\log\varepsilon|^{-3}\bigr)$ for their class (their Theorem 1.1), "with a correction of the same order as conjectured" by Brunet, Derrida, Mueller and Munier, whose phenomenological prediction they record as display (1.28) with the coefficient $6\pi^2$ of $\log|\log\varepsilon|/|\log\varepsilon^2|^3$. Since $\log L_\varepsilon=\log|\log\varepsilon|+\log 2$, the difference between the two logarithms is absorbed in the $O(L_\varepsilon^{-3})$ term. The constant term of order $L_\varepsilon^{-3}$ depends on how $\log N$ is matched to $L_\varepsilon$ and is not part of the question. Brunet and Derrida introduced the shift for fronts with a cutoff, and Bérard and Gouéré proved the $(\log N)^{-2}$ correction for a class of branching–selection particle systems.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines space-time white noise, mild solutions of the stochastic equation under conditions (1.1)–(1.8) of Mueller, Mytnik and Quastel, the rightmost-point process and the speeds $\underline{v}_\varepsilon$, $\overline{v}_\varepsilon$. The open problem is the proposition that $\varepsilon\mapsto L_\varepsilon^3\bigl(v_\varepsilon-2+\pi^2L_\varepsilon^{-2}\bigr)-6\pi^2\log L_\varepsilon$ is bounded as $\varepsilon\to 0$ for $v_\varepsilon\in\{\underline{v}_\varepsilon,\overline{v}_\varepsilon\}$, for every model in the class.

## Sources

- C. Mueller, L. Mytnik and J. Quastel, *Effect of noise on front propagation in reaction-diffusion equations of KPP type*, Inventiones Mathematicae 184 (2011), 405–453; Section 1, conditions (1.1)–(1.8), displays (1.22), (1.28), (1.30)–(1.31) and Theorem 1.1, in arXiv:0902.3423v1. <https://doi.org/10.1007/s00222-010-0292-5>
- É. Brunet, B. Derrida, A. H. Mueller and S. Munier, *Phenomenological theory giving the full statistics of the position of fluctuating pulled fronts*, Physical Review E 73 (2006), 056126. <https://doi.org/10.1103/PhysRevE.73.056126>
- É. Brunet and B. Derrida, *Shift in the velocity of a front due to a cutoff*, Physical Review E 56 (1997), 2597–2604. <https://doi.org/10.1103/PhysRevE.56.2597>
- J. Bérard and J.-B. Gouéré, *Brunet–Derrida behavior of branching-selection particle systems on the line*, Communications in Mathematical Physics 298 (2010), 323–342. <https://doi.org/10.1007/s00220-010-1067-y>
