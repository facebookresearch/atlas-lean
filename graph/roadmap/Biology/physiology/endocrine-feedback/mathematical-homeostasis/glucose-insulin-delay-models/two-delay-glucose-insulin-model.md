# Two-delay glucose–insulin model

This model of the glucose–insulin regulatory system has two explicit delays: insulin secretion responds to glucose after a delay $\tau_1$, and hepatic glucose production responds to insulin after a delay $\tau_2$. The production and utilization terms are general functions with prescribed monotonicity and saturation.

**Definition.** Let $G(t)$ and $I(t)$ be the plasma glucose and insulin concentrations, $G_{in}$ a constant glucose infusion, $d_i>0$ the insulin degradation rate and $\tau_1,\tau_2>0$ the delays. Impose $G_{in}>0$ as a page restriction. For $t\ge0$ the model is

$$G'(t)=G_{in}-f_2(G(t))-f_3(G(t))\,f_4(I(t))+f_5(I(t-\tau_2)),\qquad I'(t)=f_1(G(t-\tau_1))-d_iI(t),$$

with $I(0)=I_0>0$, $G(0)=G_0>0$, $G(t)=G_0$ on $[-\tau_1,0]$ and $I(t)=I_0$ on $[-\tau_2,0]$; at $t=0$ the derivatives are taken from the right, within $[0,\infty)$. Each $f_j$ is taken continuous on $[0,\infty)$ and continuously differentiable on $(0,\infty)$, and satisfies, for $x>0$:

1. (insulin secretion) $f_1(x)>0$, $f_1'(x)>0$, $\lim_{x\to\infty}f_1(x)=M_1$, $f_1'$ bounded by a constant $M_1'>0$, and $f_1(0)=m_1>0$;
2. (insulin-independent utilization) $f_2(0)=0$, $f_2(x)>0$, $f_2'(x)>0$, $\lim_{x\to\infty}f_2(x)=M_2$ and $f_2'(x)<M_2'$ for a constant $M_2'$;
3. (insulin-dependent utilization) $f_3(0)=0$, $f_3'(x)>0$, $0<f_3(x)\le k_3x$ for a constant $k_3>0$; $f_4(0)=m_4>0$, $f_4(x)>0$, $f_4'(x)>0$, $\lim_{x\to\infty}f_4(x)=M_4>0$ and $f_4'(x)<M_4'$ for a constant $M_4'>0$;
4. (hepatic production) $f_5(0)>0$, $f_5(x)>0$, $f_5'(x)<0$, $\lim_{x\to\infty}f_5(x)=0$, $f_5(x)\le M_5$ and $|f_5'(x)|\le M_5'$ for constants $M_5,M_5'>0$.

## Context

The source describes $f_1$ and $f_4$ as sigmoidal and $f_5$ as inversely sigmoidal. These informal descriptions motivate, but are not part of, the derivative and limit hypotheses stated here. The source's simulations use the specific forms of its predecessor; the numerical findings on ultradian insulin oscillations are not part of this definition. Under the condition $\lim_{x\to\infty}f_3(x)>(G_{in}-M_2+M_5)/m_4$, the source's Proposition 3.2(i) gives the model a [unique positive steady state](unique-positive-steady-state-of-the-two-delay-model.md). The same proposition also states that all solutions then exist on $(0,\infty)$ and are positive and bounded, which the source proves in its Appendix A from existence and uniqueness theorems for functional differential equations, treating the $f_j$ as Lipschitz on $x\ge0$; this is background from the source and is not stated here as a result. The stability of the steady state for positive delays is the subject of [delay-independent stability of the two-delay model](delay-independent-stability-of-the-two-delay-model.md).

## Expansion

This page is a definition. The source states its conditions on the $f_j$ through derivatives for $x>0$ and values at $0$; the regularity stated above is the form used here. The source's Proposition 3.2(ii), on unbounded glucose, is not stated here.

## Sources

- J. Li and Y. Kuang, "Analysis of a Model of the Glucose‐Insulin Regulatory System with Two Delays", *SIAM Journal on Applied Mathematics* 67(3) (2007) 757–776, <https://doi.org/10.1137/050634001>; published version, author-hosted copy at <https://math.la.asu.edu/~kuang/paper/twodelay.pdf>: Section 2, model (2.1), its initial conditions and conditions (i)–(iv) on $f_1,\dots,f_5$; Section 3, Proposition 3.2; Appendix A, the second part of the proof of Proposition 3.2(i).
- J. Li, Y. Kuang and C. C. Mason, "Modeling the glucose–insulin regulatory system and ultradian insulin secretory oscillations with two explicit time delays", *Journal of Theoretical Biology* 242(3) (2006) 722–735, <https://doi.org/10.1016/j.jtbi.2006.04.002>: the article in which, as the first source states, the model was proposed with specific forms of $f_1,\dots,f_5$.
