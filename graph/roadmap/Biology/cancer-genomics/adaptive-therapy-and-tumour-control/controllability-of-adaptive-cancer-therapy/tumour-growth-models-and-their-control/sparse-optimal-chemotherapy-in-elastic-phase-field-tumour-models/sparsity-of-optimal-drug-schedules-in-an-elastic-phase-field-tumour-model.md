# Sparsity of optimal drug schedules in an elastic phase-field tumour model

Let $P$ be the [data of the elastic phase-field control problem](../../control-problem.md) in dimension $d$ — a Cahn–Hilliard tumour model with nutrient, coupled to quasistatic linear elasticity, whose controls are the boundary nutrient supply $w_1$, the cytotoxic drug $w_2$ and the nutrient-modulating drug $w_3$ — and let it satisfy [the hypotheses (A1)–(A8) and the control bounds](../../assumptions-2.md). Let the [admissible](../../admissible.md) control $\mathbf w = (w_1,w_2,w_3)$ with [weak solution](../../is-weak-solution-4.md) $X = (\varphi,\mu,\sigma,\mathbf u)$ be [optimal](../../is-optimal-2.md) for the [cost](../../cost-5.md), whose drug terms are penalized in $L^1(0,T)$ with weights $\gamma_4, \gamma_5$ as well as in $L^2$ with weights $\gamma_2, \gamma_3$. Then:

- the [adjoint system](../../is-adjoint.md) for $\mathbf w$ and $X$ has a weak solution $Y = (p,q,r,\mathbf s)$, and any two of its weak solutions $Y$ and $Y'$ have $p$, $q$, $r$ and every component $s_i$ equal almost everywhere on $Q = (0,T)\times\Omega$;
- every weak solution $Y$ of that adjoint system satisfies, with $\mathbf w$ and $X$, [the first-order optimality system](../../first-order-conditions.md);
- if $\gamma_2 > 0$ and $\gamma_4 > 0$, then for almost every $t \in (0,T)$,

    $$
    w_2(t) = 0 \iff \int_\Omega k(\varphi(t,x))\,p(t,x)\,dx \le \gamma_4 ;
    $$

- if $\gamma_3 > 0$ and $\gamma_5 > 0$, then for almost every $t \in (0,T)$,

    $$
    w_3(t) = 0 \iff -\gamma_5 \le \int_\Omega h(\varphi(t,x))\,r(t,x)\,dx .
    $$

Here $k$ is the model's apoptosis response and $h$ its nutrient-consumption response, both bounded and Lipschitz by (A3). The two equivalences hold for every weak solution of the adjoint system, which the first item shows is unique in $p$, $q$, $r$ and $\mathbf s$ up to null sets.

## Remarks

The source's claims beyond the statement above. Its Corollary 5.1 is stated by [Large $L^1$ weights switch the cytotoxic drug off](../../exists-gamma-is-optimal-w-eq-zero.md) and [Large $L^1$ weights switch the nutrient-modulating drug off](../../exists-gamma-is-optimal-w-eq-zero-2.md), its well-posedness Theorems 1 and 2 by [Well-posedness of the elastic phase-field tumour system](../../exists-unique-weak-solution.md), and the existence of a minimizer, its Theorem 5, by [Existence of an optimal therapy in the elastic phase-field tumour model](../../exists-is-optimal-2.md). The Fréchet differentiability of the control-to-state map, its Theorem 4, has no page: it enters the statement above only through the first-order optimality system.

The source's printed strong form (4.15) of the adjoint system writes its displacement equation as $\mathbf f_2 = \operatorname{div}(\mathcal C(\mathcal E(\mathbf s) + \mathcal H))$, the opposite sign of the weak form its Theorem 6 solves, and interchanges $\Sigma_D$ and $\Sigma_N$ in the two elasticity boundary conditions; the [adjoint system](../../is-adjoint.md) page states the weak form, with $\mathbf s$ vanishing on the clamped part of the boundary.

## Sources

- Harald Garcke, Kei Fong Lam, Andrea Signori, "Sparse Optimal Control of a Phase Field Tumor Model with Mechanical Effects", *SIAM Journal on Control and Optimization* 59 (2021), 1555–1580, <https://doi.org/10.1137/20m1372093>; read in arXiv:2010.03767v1, <https://arxiv.org/abs/2010.03767v1>: the state system and the control problem (Sections 1 and 2, with (2.2) and (5.1)), the hypotheses (A1)–(A8), Theorems 3, 6 and 7, (4.1)–(4.2), (4.15)–(4.16) and (5.3)–(5.4), and Corollary 5.1. The published version was not read, and its numbering was not compared with the preprint's.
