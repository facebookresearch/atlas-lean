# Optimal therapy for a non-local Cahn-Hilliard tumour model via maximal regularity

An overview of Fornoni's maximal-regularity and optimal-control theory for a non-local Cahn-Hilliard tumour model, and of the pages that state its parts. This page states no result of its own: every statement named below is on the page it links, all of them in [Controllability of adaptive cancer therapy](../../README.md).

## The model

On a bounded connected [domain of class $C^2$](../../is-c2-domain.md) $\Omega\subset\mathbb{R}^N$, $N\in\{2,3\}$, over $Q_T=(0,T)\times\Omega$, the [non-local Cahn-Hilliard tumour model](../../model-5.md) carries the tumour phase variable $\phi$ ($\phi=1$ tumour, $\phi=-1$ healthy tissue), its [chemical potential](../../chemical-potential.md) $\mu=AF'(\phi)+Ba\,\phi-BJ*\phi-\chi\sigma$ and the nutrient $\sigma$, with a cytotoxic control $u$ and a nutrient control $v$:

$$\partial_t\phi-\Delta\mu=P(\phi)\big(\sigma+\chi(1-\phi)-\mu\big)-h(\phi)\,u,\qquad \partial_t\sigma-\Delta\sigma+\chi\Delta\phi=-P(\phi)\big(\sigma+\chi(1-\phi)-\mu\big)+v,$$

with $\partial_n\mu=\partial_n(\sigma-\chi\phi)=0$ on $\partial\Omega$. Here $F$ is a regular double-well potential, $P\ge0$ a proliferation function in the [proliferation flux](../../flux-2.md), $h$ a bounded therapy response, $J$ a symmetric interaction kernel entering through the [non-local convolution over the domain](../../convolve.md) and its [kernel mass](../../kernel-mass-2.md) $a=J*1$, and $\chi\ge0$ a chemotaxis coefficient.

The source's hypotheses are pages of their own: the [standing hypotheses A1–A7](../../standing-hypotheses.md), with [A1](../../a1.md), [A2 on the interaction kernel](../../a2.md), [A3](../../a3.md), [A4](../../a4.md), [A5](../../a5.md), [A6](../../a6.md) and [A7](../../a7.md); [B1](../../b1.md) with the [admissible kernel](../../is-admissible-kernel-2.md), [B2](../../b2.md), [B3 and B4](../../b34.md), [B7](../../b7.md) and [C4](../../c4.md). The compatible initial data are those of [$M^{s,p}$](../../is-compatible-wsp.md) and the [compatible $H^2$ data](../../is-compatible-h2.md). Two structural facts about the model need no PDE theory and are proved: the [non-local interaction energy identity](../../nonlocal-energy-identity.md) and the [strong monotonicity of the local chemical potential under A3](../../strong-mono.md).

Solutions come in the degrees the theory needs: the [variational solution on $(0,\tau)$](../../is-state-solution-2.md), the [weak solution](../../is-weak-solution-6.md), the [strong solution](../../is-strong-solution-2.md) and the [maximal regular solution](../../is-max-reg-solution.md), in the [weak class](../../is-weak-class.md), the [strong class](../../is-strong-class.md), the [weighted maximal-regularity class](../../is-max-reg-class.md) and the [class $L^\infty(0,\tau;L^2)\cap L^2(0,\tau;H^1)$](../../is-linfty-l2-class.md).

## Well-posedness

[Local maximal regularity with a blow-up alternative](../../exists-unique-maximal-regular-solution.md) gives a unique maximal regular solution for compatible $M^{s,p}$ data, which either reaches $T$ or blows up in $(W^{s,p}(\Omega))^2$. Without chemotaxis and with a bounded proliferation function, [weak solutions are bounded and Hölder continuous](../../weak-solution-bounded-holder.md) and [the maximal regular solution is global](../../maximal-regular-solution-global.md). For compatible $H^2$ data there is [a unique strong solution](../../exists-unique-strong-solution.md), and [strong solutions depend Lipschitz-continuously on the controls and the initial data](../../strong-solution-lipschitz.md).

## The therapy problem and its optimality system

The [tracking-type optimal control problem](../../control-problem-2.md) weighs the final and space-time tumour and nutrient targets against the two control costs in its [tracking cost](../../cost-8.md), which is [nonnegative](../../cost-nonneg-5.md), under [C1](../../c1.md) on the weights, [C2](../../c2.md) on the targets and [C3](../../c3.md) on the box bounds. The controls range over the [admissible cytotoxic controls $\mathcal U_{ad}$](../../uad-2.md) and the [admissible nutrient controls $\mathcal V_{ad}$](../../vad.md), instances of the [box-constrained admissible set on a measure space](../../admissible-5.md), which is [convex](../../convex-admissible.md) and [contains its lower bound](../../lower-mem-admissible.md); an [optimal control of (CP)](../../is-optimal-control-2.md) is an admissible pair whose strong state minimizes the cost.

Without chemotaxis, [an optimal therapy exists](../../exists-optimal-control-2.md). The control-to-state map is [Fréchet differentiable](../../control-to-state-frechet.md), with derivative the [linearised system around a state](../../is-linearized-solution-3.md); the [adjoint system](../../is-adjoint-solution-2.md) is [uniquely weakly solvable](../../exists-unique-adjoint.md); and an optimal therapy satisfies the [first-order variational inequality](../../optimality-vi.md), which is the [first-order necessary optimality condition](../../optimal-control-variational-inequality.md). When both control weights are positive that inequality is [the pointwise projection formula for the optimal therapy](../../optimality-vi-iff-projection.md), through the [pointwise projection onto a box](../../project-box.md) and the [scalar form of that equivalence](../../vi-iff-ae-eq-project-box.md).

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn-Hilliard tumour growth model*, arXiv:2402.04204 (Theorem 3.10, Theorems 4.7, 4.8 and 4.11, Theorems 5.2, 5.5, 5.7 and 5.9). <https://doi.org/10.48550/arXiv.2402.04204> Published version: Journal of Differential Equations 410 (2024) 382–448, <https://doi.org/10.1016/j.jde.2024.07.036>.
