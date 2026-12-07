# One-compartment delay model of glucose–insulin interaction

This model of the glucose–insulin loop has a single insulin compartment and one explicit delay in the effect of insulin on hepatic glucose production. It replaces the auxiliary delay variables of the six-equation Sturis model.

**Definition.** Let $I(t)$ and $G(t)$ be the quantities of insulin and glucose. Let $\tau_0>0$ be the insulin lifetime, $G_{in}>0$ the glucose input, $q>0$ a constant and $\tau>0$ the delay; $G_{in}>0$ and $q>0$ are stated in the source, and $\tau_0,\tau>0$ are taken here for the lifetime and the delay. The model is

$$\frac{dI}{dt}=f_1(G)-\frac{1}{\tau_0}I,\qquad \frac{dG}{dt}=G_{in}-f_2(G)-qG\,f_4(I)+f_5\bigl(I(t-\tau)\bigr),\qquad t>0,$$

with history $I(s)=I_0(s)\ge0$ for $s\in[-\tau,0]$, $I_0(0)>0$, and $G(0)=G_0>0$. The history $I_0$ is taken continuous, $f_1,f_2,f_5$ continuous on $[0,\infty)$ and continuously differentiable on $(0,\infty)$, and $f_4$ continuously differentiable on $(0,\infty)$; the source states the conditions below. The functions satisfy:

- $f_1(G)>0$ and $f_1'(G)>0$ for $G>0$, $f_1(0)>0$, and $f_1(G)\to a$ as $G\to\infty$ for a constant $a>0$;
- $f_2(G)>0$ and $f_2'(G)>0$ for $G>0$, $f_2(0)=0$, and $f_2(G)\to b$ as $G\to\infty$ for a constant $b>0$;
- $f_4(I)>0$ and $f_4'(I)>0$ for $I>0$, $f_4(I)\to d$ as $I\to0$ and $f_4(I)\to e$ as $I\to\infty$, for constants $d,e>0$;
- $f_5(I)>0$ and $f_5'(I)<0$ for $I>0$, $f_5(0)>0$, and $f_5(I)\to0$ as $I\to\infty$.

Here $f_1$ is pancreatic insulin production, $f_2$ insulin-independent glucose uptake, $qGf_4(I)$ insulin-dependent utilization, and $f_5$ hepatic glucose production. The source keeps Sturis's subscripts and has no $f_3$, its role being played by the linear factor $qG$.

## Context

The source proves positivity and boundedness of solutions. It also gives conditions for global convergence to the equilibrium: a comparison-principle result for a reduced equation and a Lyapunov-functional result for small delays that uses the specific Sturis forms of its Appendix A. Neither is stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition.

## Sources

- D. L. Bennett and S. A. Gourley, "Global stability in a model of the glucose-insulin interaction with time delay", *European Journal of Applied Mathematics* 15(2) (2004) 203–221, <https://doi.org/10.1017/s0956792504005479>; cited in the copy in the University of Surrey repository, <https://openresearch.surrey.ac.uk/esploro/outputs/journalArticle/Global-Stability-in-a-Model-of/99513021502346>, whose pages carry the journal's typeset text and pagination: Section 2 (p. 204), model (2.1) and the meaning of its terms; Section 2.1, positivity and boundedness; Appendix B (p. 220), the assumptions on $f_1,f_2,f_4,f_5$.
