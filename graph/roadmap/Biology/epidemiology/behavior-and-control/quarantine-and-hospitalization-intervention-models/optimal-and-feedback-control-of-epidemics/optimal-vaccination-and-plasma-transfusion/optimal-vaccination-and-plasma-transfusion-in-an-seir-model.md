# Optimal vaccination and convalescent-plasma transfusion in an SEIR model

**Control system.** Fractions $s,e,i,r$ follow an SEIR model with transmission rate $\beta>0$, incubation rate $\gamma>0$ and recovery rate $\mu>0$, controlled by a vaccination rate $u(t)$ (moving susceptibles directly to $r$) and a plasma-transfusion rate $p(t)$ (a recovered donor's plasma cures an infective, an interaction term $p\,r\,i$):

$$\dot s=-\beta si-us,\qquad \dot e=\beta si-\gamma e,\qquad \dot i=\gamma e-\mu i-p\,r\,i,\qquad \dot r=\mu i+p\,r\,i+us .$$

The single-control systems are the cases $p\equiv0$ and $u\equiv0$. The control $u$ is bounded between $0$ and $u_{\max}\le1$, and the control $p$ satisfies $0\le p\le p_{\max}\le1$: the admissible controls are the pairs $(u,p)\in\bigl(L^\infty(0,T)\bigr)^2$ with $0\le u(t)\le u_{\max}$ and $0\le p(t)\le p_{\max}$ for all $t\in[0,T]$. The initial data are $s(0),e(0),i(0),r(0)\ge0$, and the state variables satisfy $s(t)+e(t)+i(t)+r(t)=1$ for all $t\in[0,T]$.

**Theorem (vaccination-only problem).** For the problem of maximizing $J_1(u)=\int_0^T\bigl(-i(t)-u(t)^2\bigr)\,dt$ over the admissible vaccination controls $u$ (with $p\equiv0$), with fixed final time $T>0$, there is an optimal solution, and every optimal control satisfies

$$u^*(t)=\min\Bigl\{\max\Bigl\{0,\ \frac{(\lambda_4(t)-\lambda_1(t))\,s(t)}{2}\Bigr\},\ u_{\max}\Bigr\}\quad\text{for almost every } t\in[0,T],$$

where $(s,e,i,r)$ is its state and the adjoint functions solve $\dot\lambda_1=-\lambda_1(-\beta i-u)-\lambda_2\beta i-\lambda_4u$, $\dot\lambda_2=\gamma(\lambda_2-\lambda_3)$, $\dot\lambda_3=1+\beta s(\lambda_1-\lambda_2)+\mu(\lambda_3-\lambda_4)$, $\dot\lambda_4=0$, with the transversality conditions $\lambda_i(T)=0$, $i=1,\dots,4$.

Moreover $\lambda_4\equiv0$, so $u^*(t)=\min\{\max\{0,-\lambda_1(t)s(t)/2\},u_{\max}\}$ for almost every $t\in[0,T]$.

**Theorem (plasma-only and combined problems).** For the problem $(OC_3)$ of maximizing $J_3(p)=\int_0^T\bigl(-i(t)-p(t)^2\bigr)\,dt$ over the admissible plasma controls $p$ (with $u\equiv0$), and for the problem $(OC_5)$ of maximizing $J_5(u,p)=\int_0^T\bigl(-i(t)-u(t)^2-p(t)^2\bigr)\,dt$ over the admissible pairs, with fixed final time $T>0$, there is an optimal solution. Every optimal control of $(OC_3)$ satisfies

$$p^*(t)=\min\Bigl\{\max\Bigl\{0,\ \frac{(\lambda_4(t)-\lambda_3(t))\,r(t)\,i(t)}{2}\Bigr\},\ p_{\max}\Bigr\}\quad\text{for almost every } t\in[0,T],$$

where $(s,e,i,r)$ is its state and the adjoint functions solve $\dot\lambda_1=\beta i(\lambda_1-\lambda_2)$, $\dot\lambda_2=\gamma(\lambda_2-\lambda_3)$, $\dot\lambda_3=1+\beta s(\lambda_1-\lambda_2)+(\mu+p\,r)(\lambda_3-\lambda_4)$, $\dot\lambda_4=p\,i\,(\lambda_3-\lambda_4)$, with the transversality conditions $\lambda_i(T)=0$, $i=1,\dots,4$. Every optimal pair $(u^*,p^*)$ of $(OC_5)$ satisfies both projection formulas, for $u^*$ and for $p^*$, for almost every $t\in[0,T]$, with these adjoint equations but for the first, which is $\dot\lambda_1=-\lambda_1(-\beta i-u)-\lambda_2\beta i-\lambda_4u$, as in the vaccination problem.

## Remarks

**The source's version.** Couras, Area, Nieto, Silva and Torres state their Theorem 1 as: "The optimal control problem $(OC_{1})$ with fixed final time $T$ admits a unique optimal solution $\left(s^{*}(\cdot),e^{*}(\cdot),i^{*}(\cdot),r^{*}(\cdot)\right)$ associated to the optimal control $u^{*}(\cdot)$ given by $u^{*}(t)=\min\left\{\max\left\{0,\frac{(\lambda_{4}(t)-\lambda_{1}(t))\,s(t)}{2}\right\},u_{\max}\right\}$ on $[0,T]$, where the adjoint functions $\lambda_{i}$ satisfy" the adjoint system above, "with the transversality conditions $\lambda_{i}(T)=0$, $i=1,\ldots,4$" (Section 3), where $(OC_1)$ maximizes $J_1$ over the admissible controls. Their proof obtains the formula from the maximality condition of the Pontryagin Maximum Principle, which "holds almost everywhere on $[0,T]$" (Section 3); the statement gives the formula for almost every $t$, see the Expansion.

Of uniqueness, their proof reads: "The uniqueness of the optimal control $u^{*}$ comes from the boundedness of the state and adjoint functions and the Lipschitz property of system (2) (see [9, 26] and references cited therein)" (Section 3). The statement does not state uniqueness, see the Expansion.

They write that the convexity of the costs and the Lipschitz property of the systems "ensure the existence of an optimal control $\left(u^{*}(\cdot),p^{*}(\cdot)\right)$ for the optimal control problems $(OC_{1})$–$(OC_{5})$", and that "The obtained result, here formulated and proved for the optimal control problem $(OC_{1})$, can be trivially extended to the other optimal control problems $(OC_{i})$, $i=2,\ldots,5$" (Section 3). There $(OC_2)$ maximizes $J_2=\int_0^T(r-i-u^2)\,dt$ for the vaccination system, $(OC_3)$ and $(OC_4)$ maximize $J_3=\int_0^T(-i-p^2)\,dt$ and $J_4=\int_0^T(r-i-p^2)\,dt$ for the plasma system, and $(OC_5)$ maximizes $J_5=\int_0^T(-i-u^2-p^2)\,dt$ for the combined system; they print no formula for an optimal plasma rate. The plasma and combined formulas are derived, see the Expansion.

Of their numerical solutions they write that "in contrast to the vaccine control, here the control $p(\cdot)$ peaks later in time (see Figures 6 and 7)" (Section 4.2.2) and, for the combined problem, that "the peak of the vaccination rate occurs before the peak of the plasma transfusion rate" (Section 4.2.3).

The source leaves the signs of the rates $\beta$, $\gamma$, $\mu$ and of the final time $T$ implicit; they are positive as rates and as a time horizon.

## Expansion

Existence follows from Filippov–Cesari: the state equations are Lipschitz in the state, affine in the controls, and the running cost is convex in $u$ over a compact convex control set. The Hamiltonian $H=-i-u^2+\lambda\cdot f(x,u)$ is strictly concave in $u$, so its maximizer over $[0,u_{\max}]$ is the projection of the stationary point $u=(\lambda_4-\lambda_1)s/2$; the source gives no argument for uniqueness beyond its citation of [9, 26], so the page does not state it. The adjoint equations are $\dot\lambda=-\partial H/\partial x$ with transversality $\lambda(T)=0$, since there is no terminal cost.

The following is derived here, not stated in the source. The formula holds only almost everywhere: changing an optimal control $u^*$ at a single time $t_0$ to another value in $[0,u_{\max}]$ leaves its state, its adjoints and $J_1$ unchanged, so the new control is optimal too, and when $u_{\max}>0$ it differs from the formula at $t_0$. Since $\dot\lambda_4=0$ and $\lambda_4(T)=0$, $\lambda_4\equiv0$, so $u^*(t)=\min\{\max\{0,-\lambda_1(t)s(t)/2\},u_{\max}\}$ for almost every $t$. The same Pontryagin argument applies to the plasma-only problem $(OC_3)$ and the combined problem $(OC_5)$, whose Hamiltonians $H=-i-p^2+\lambda\cdot f$ and $H=-i-u^2-p^2+\lambda\cdot f$ have $p$-part $p\,r\,i\,(\lambda_4-\lambda_3)-p^2$, strictly concave in $p$. For $(OC_3)$, every optimal plasma rate satisfies $p^*(t)=\min\{\max\{0,(\lambda_4(t)-\lambda_3(t))\,r(t)\,i(t)/2\},p_{\max}\}$ for almost every $t$, with adjoints $\dot\lambda_1=\beta i(\lambda_1-\lambda_2)$, $\dot\lambda_2=\gamma(\lambda_2-\lambda_3)$, $\dot\lambda_3=1+\beta s(\lambda_1-\lambda_2)+(\mu+p\,r)(\lambda_3-\lambda_4)$, $\dot\lambda_4=p\,i\,(\lambda_3-\lambda_4)$ and $\lambda_i(T)=0$. For $(OC_5)$, every optimal pair satisfies both projection formulas for almost every $t$, with these adjoints but for the first equation, which is $\dot\lambda_1=-\lambda_1(-\beta i-u)-\lambda_2\beta i-\lambda_4u$, as in the vaccination problem; there $\lambda_4$ need not vanish.

## Sources

- J. Couras, I. Area, J. J. Nieto, C. J. Silva and D. F. M. Torres, "Optimal Control of Vaccination and Plasma Transfusion with Potential Usefulness for Covid-19", in P. Agarwal, J. J. Nieto, M. Ruzhansky and D. F. M. Torres (eds.), *Analysis of Infectious Disease Problems (Covid-19) and Their Global Impact*, Infosys Science Foundation Series, Springer, Singapore (2021), 509–525, <https://doi.org/10.1007/978-981-16-2450-6_23>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2010.04146v1.
- J. Couras, I. Area, J. J. Nieto, C. J. Silva and D. F. M. Torres, "Optimal control of vaccination and plasma transfusion with potential usefulness for COVID-19", arXiv:2010.04146v1 (2020), Section 2 (controlled SEIR systems), Section 3 (the optimal control problems and Theorem 1, numbered 3.1 in the ar5iv rendering) and Section 4 (numerical results), <https://doi.org/10.48550/arXiv.2010.04146>.
