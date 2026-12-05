# Optimal chemotherapy in a nonlocal transport model of solid tumor growth

**Model.** Let $p(t,x)\ge0$ be the tumor cell density and $d(t,x)\ge0$ the drug concentration on $[0,T]\times\mathbb{R}^N$, driven by an infusion rate $I(t)$ from the admissible set

$$U_{ad}=\{u\in L^\infty(0,T):\ 0\le u(t)\le M_{tol}\ \text{a.e.}\}.$$

Cells move with a *nonlocal* velocity depending on the convolution $w_p(t,x)=\int_\Omega K(x,y)\,p(t,y)\,dy$ over a fixed domain $\Omega\subseteq\mathbb{R}^N$ of nonlocal sensitivity (long-range cell–cell interaction), proliferate at rate $F(p)$ and are killed at rate $C(d,p)$; the drug diffuses and is supplied through $\Gamma(I,d)$:

$$\partial_t p+\operatorname{div}\bigl(\mathrm V[w_p]\,p\bigr)=F(p)-C(d,p),\qquad \partial_t d-\operatorname{div}\bigl(D(x)\nabla d\bigr)=\Gamma(I(t),d),$$

with $p(0)=p_0$, $d(0)=d_0$. The cost balances cumulative tumor burden, toxicity and final tumor size, with weights $\alpha,\beta,\gamma>0$:

$$J(I)=\int_0^T\Bigl[\alpha\int_{\mathbb{R}^N}p(t,x)\,dx+\beta I(t)^2\Bigr]dt+\gamma\int_{\mathbb{R}^N}p(T,x)\,dx .$$

**Hypotheses.** $D\in C^1_b$ is uniformly elliptic ($0<D_0\le D\le D_1$); $d_0\in H^2\cap L^\infty$, $p_0\in L^\infty\cap W^{1,1}$; $\Gamma:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ is Lipschitz in its second variable, and there is $g\in L^2(\mathbb{R}^N)\cap L^\infty(\mathbb{R}^N)$ with $|\Gamma(I(t),d(t,x))|\le g(x)\,(1+|I(t)|+|d(t,x)|)$ for all $(t,x)\in[0,T]\times\mathbb{R}^N$; $F:\mathbb{R}\to\mathbb{R}$ and $C:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ are Lipschitz ($C$ in its second variable), and there is $h\in L^1(\mathbb{R}^N)\cap L^\infty(\mathbb{R}^N)$ with $|F(p(t,x))-C(d(t,x),p(t,x))|\le h(x)\,(1+|p(t,x)|)$ for all $(t,x)\in[0,T]\times\mathbb{R}^N$ (the source's (A3)–(A4) and (A6)–(A7)); $K\in C^2_b\cap L^1$; $\mathrm V\in C^2_b(\mathbb{R};\mathbb{R}^N)$ (assumptions (A1)–(A9)); for the optimality system additionally $F,C,\Gamma\in C^1_b$, $K$ vanishes on $\partial\Omega$ and $\mathrm V(0)=\mathrm V'(0)=0$ ((A10)–(A12)).

**Adjoint system.** For $I \in U_{ad}$ with state $(p,d)$, write $g(d,p) = F'(p) - \partial_2 C(d,p)$, where $\partial_1, \partial_2$ denote derivatives in the first and second argument and $\mathrm V'$ is the derivative of $\mathrm V$. The adjoint state $(q,r) \in C(0,T;L^\infty(\mathbb{R}^N)) \times C(0,T;H^1(\mathbb{R}^N))$ is the unique solution (the source's (48) and Lemma 4.3) of the backward system on $(0,T) \times \mathbb{R}^N$

$$-\partial_t q - \mathrm V[w_p] \cdot \nabla q - \int_\Omega K(y,x)\,\big(p\,\mathrm V'[w_p] \cdot \nabla q\big)(t,y)\,dy - g(d,p)\,q = \alpha, \qquad -\partial_t r - \operatorname{div}\big(D(x)\nabla r\big) - \partial_2\Gamma(I,d)\,r = -\partial_1 C(d,p)\,q,$$

with terminal data $q(T,\cdot) = \gamma$ and $r(T,\cdot) = 0$. (The source's (48) prints $+g(d,p)\,q$, $+\partial_2\Gamma(I,d)\,r$ and $-\partial_2 C(d,p)\,q$; the signs and index above are the ones its proof of Theorem 4.2 uses when it pairs (48) with the linearized system of Lemma 4.1, and the projection formula in item 3 is derived with them.)

**Theorem.**

1. *(Well-posedness.)* For each fixed $I\in L^\infty(0,T)$, the system has a unique solution $(p,d)\in C(0,T;L^1(\mathbb{R}^N))\times C(0,T;H^1(\mathbb{R}^N))$ with $\|p(t)\|_{L^1}\le C_1(\|p_0\|_{L^1}+T)$, $\|p(t)\|_{L^\infty}\le C_2(\|p_0\|_{L^\infty}+T)$, $\|d(t)\|_{L^2}\le C_3(1+\|d_0\|_{L^2}+\|I\|_{L^2(0,T)})$ and $\|d\|_{L^\infty L^\infty}\le C_4(1+\|d_0\|_{L^\infty}+\|I\|_{L^\infty(0,T)})$; for $I\in U_{ad}$, nonnegative data give nonnegative $p,d$.
2. *(Existence.)* There is an optimal infusion $I^*\in U_{ad}$ minimizing $J$.
3. *(Optimality.)* The control-to-state map and $J$ are Gâteaux differentiable, and with the adjoint state $(q,r)$ of $I^*$ defined above,

$$I^*(t)=\max\Bigl\{0,\ \min\Bigl\{M_{tol},\ -\frac{1}{2\beta}\int_{\mathbb{R}^N}\partial_1\Gamma(I^*,d^*)\,r(t,x)\,dx\Bigr\}\Bigr\}\quad\text{a.e. }t\in[0,T].$$

## Remarks

Bouhamidi, El Harraki and Melouani state Theorem 3.1 "for $I \in L^\infty(\mathbb{R}^N)$ fixed"; its estimates (9) and (10) take the norms $\|I\|_{L^2(0,T)}$ and $\|I\|_{L^\infty(0,T)}$ of the infusion rate, a function of $t$. They prove the non-negativity "For $I \in U_{ad}$ fixed" (Lemma 3.1).

Their assumptions (A4) and (A7) read "There exists $g \in L^2(\mathbb{R}^N) \cap L^\infty(\mathbb{R}^N)$ such that: $\forall (t,x) \in [0,T]\times\mathbb{R}^N$, $|\Gamma(I(t)),d(t,x))| \le g(x)(1 + |I(t)| + |d(t,x)|)$" and "There exists $h \in L^1(\mathbb{R}^N) \cap L^\infty(\mathbb{R}^N)$ such that: $\forall (t,x) \in [0,T]\times\mathbb{R}^N$, $|F(p(t,x)) - C(d(t,x),p(t,x))| \le h(x)(1 + |p(t,x)|)$" (Section 2), and the hypotheses above state them as written, along the solution $(p,d)$. Read as conditions on $\Gamma$, $F$ and $C$ for all values of their arguments, they force $\Gamma = 0$ and $F(p) = C(d,p)$ for all $d, p$; see the Expansion.

## Expansion

The drug equation is solved first by the analytic semigroup of the uniformly elliptic operator $-\operatorname{div}(D\nabla\cdot)$ plus Gronwall; with $d$ frozen, the nonlocal balance law is solved along characteristics $\mathrm X[t,x]$ of the velocity $\mathrm V[w_p]$ with a fixed-point argument, the Jacobian $\det D_x\mathrm X=\exp(-\int\operatorname{div}\mathrm V)$ giving the $L^\infty$ bound. Existence of a minimizer follows from weak-$*$ compactness of $U_{ad}$, continuity of the control-to-state map, and convexity of the quadratic toxicity term. The variational inequality $\int_0^T(2\beta I^*+\int\partial_1\Gamma\,r\,dx)(v-I^*)\,dt\ge0$ for all $v\in U_{ad}$ is equivalent to the projection formula in item 3: the dose is the unconstrained stationary point clipped to $[0,M_{tol}]$.

Derived here, not stated in the source: for $N\ge1$, read for all $x\in\mathbb{R}^N$ and all values of the arguments, (A4) and (A7) force $\Gamma=0$ and $F(p)=C(d,p)$. For every $\varepsilon>0$ the set $\{|g|\ge\varepsilon\}$ has measure at most $\|g\|_{L^2}^2/\varepsilon^2$, which is finite, while $\mathbb{R}^N$ has infinite measure, so some $x$ has $|g(x)|<\varepsilon$; then $|\Gamma(i,\delta)|\le\varepsilon(1+|i|+|\delta|)$ for all real $i,\delta$, and letting $\varepsilon\to0$ gives $\Gamma(i,\delta)=0$. The same argument with $h\in L^1(\mathbb{R}^N)$, whose set $\{|h|\ge\varepsilon\}$ has measure at most $\|h\|_{L^1}/\varepsilon$, gives $|F(\pi)-C(\delta,\pi)|\le\varepsilon(1+|\pi|)$ for every $\varepsilon>0$, so $F(\pi)=C(\delta,\pi)$ for all real $\delta,\pi$.

## Sources

- Yassine Melouani, Abderrahman Bouhamidi, Imad El Harraki, "Optimal control of medical drug in a nonlocal model of solid tumor growth", Journal of Mathematical Analysis and Applications 560 (2026), 130573, <https://doi.org/10.1016/j.jmaa.2026.130573>. Published version of arXiv:2503.09208, cited next; locators there refer to the arXiv version.
- A. Bouhamidi, I. El Harraki, Y. Melouani, "Optimal Control of Medical Drug in a Nonlocal Model of Solid Tumor Growth", arXiv:2503.09208 (2025), Section 2 (model, Assumptions (A1)–(A12), cost functional), Theorem 3.1, Lemma 3.1, Theorem 3.2, Lemma 4.1 (linearized system), adjoint system (48) and Lemma 4.3, Theorems 4.1–4.2 and Corollary 4.1. <https://doi.org/10.48550/arXiv.2503.09208>
