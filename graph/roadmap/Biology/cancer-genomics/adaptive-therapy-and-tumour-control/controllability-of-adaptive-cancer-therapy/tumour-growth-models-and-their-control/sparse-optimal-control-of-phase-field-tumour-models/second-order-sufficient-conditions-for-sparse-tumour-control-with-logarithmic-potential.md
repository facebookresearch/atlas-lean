# Second-order sufficient conditions for sparse optimal control of a phase-field tumour model with logarithmic potential

**State system.** On a smooth bounded $\Omega\subset\mathbb R^3$, $Q=\Omega\times(0,T)$, with $\alpha,\beta>0$, the chemical potential $\mu$, tumour fraction $\varphi$ and nutrient $\sigma$ solve the viscous Cahn–Hilliard–reaction–diffusion system

$$\begin{aligned} \alpha\partial_t\mu+\partial_t\varphi-\Delta\mu&=P(\varphi)\big(\sigma+\chi(1-\varphi)-\mu\big)-h(x,t)\,u_1,\\ \beta\partial_t\varphi-\Delta\varphi+F_1'(\varphi)+F_2'(\varphi)&=\mu+\chi\sigma,\\ \partial_t\sigma-\Delta\sigma&=-\chi\Delta\varphi-P(\varphi)\big(\sigma+\chi(1-\varphi)-\mu\big)+u_2, \end{aligned}$$

with homogeneous Neumann conditions, where $F_1$ is the singular logarithmic part of the double-well potential (e.g. $F_1(r)=(1+r)\log(1+r)+(1-r)\log(1-r)$ on $(-1,1)$), $F_2$ is smooth, $u_1$ is a cytotoxic drug acting through $h$ and $u_2$ a nutrient supply. Assume (the source's (A1)–(A6)): $\alpha,\beta,\chi>0$; $F=F_1+F_2$ with $F_2\in C^5(\mathbb R)$ having Lipschitz $F_2'$, and $F_1:\mathbb R\to[0,+\infty]$ convex and lower semicontinuous with $F_1(0)=0$, $F_1|_{(-1,1)}\in C^5(-1,1)$ and $F_1'(r)\to\mp\infty$ as $r\to\mp1$; $P\in C^3(\mathbb R)\cap W^{3,\infty}(\mathbb R)$ and $h\in L^\infty(Q)$ nonnegative and bounded; initial data $\mu_0,\sigma_0\in H^1(\Omega)\cap L^\infty(\Omega)$ and $\varphi_0\in H^2(\Omega)$ with $\partial_\nu\varphi_0=0$ and $-1<\min\varphi_0\le\max\varphi_0<1$; constants $\underline u_i<\overline u_i$; and $R>0$ with $\mathcal U_{ad}\subset\{\mathbf u\in L^\infty(Q)^2:\|\mathbf u\|_{L^\infty(Q)^2}<R\}$. For controls in the box $\mathcal U_{ad}=\{\underline u_i\le u_i\le\overline u_i\}$ the system is well posed with strong solutions and $\varphi$ stays uniformly separated from $\pm1$, so the control-to-state map $\mathcal S$ is twice Fréchet differentiable.

**Control problem.** Minimize

$$\widehat J(\mathbf u)=\frac{b_1}{2}\int_Q|\varphi-\widehat\varphi_Q|^2+\frac{b_2}{2}\int_\Omega|\varphi(T)-\widehat\varphi_\Omega|^2+\frac{b_3}{2}\int_Q|\mathbf u|^2+\kappa\int_Q\big(|u_1|+|u_2|\big)$$

over $\mathcal U_{ad}$, with $b_1,b_2\ge0$, $b_3>0$, $\kappa>0$, targets $\widehat\varphi_\Omega\in H^1(\Omega)$, $\widehat\varphi_Q\in L^2(Q)$ (the source's (C1)–(C2)), and $\underline u_i<0<\overline u_i$. Write $\widehat J_1$ for the smooth part.

**Adjoint system.** For $\mathbf u^*\in\mathcal U_{ad}$ with state $(\mu^*,\varphi^*,\sigma^*)=\mathcal S(\mathbf u^*)$, the adjoint state $(p^*,q^*,r^*)=(p,q,r)$ is the unique weak solution (the source's (3.1)-(3.13)) of the backward system

$$\begin{aligned} -\partial_t p-\beta\partial_t q-\Delta q+\chi\Delta r+F''(\varphi^*)\,q-P'(\varphi^*)\big(\sigma^*+\chi(1-\varphi^*)-\mu^*\big)(p-r)+\chi P(\varphi^*)(p-r)&=b_1(\varphi^*-\widehat\varphi_Q),\\ -\alpha\partial_t p-\Delta p-q+P(\varphi^*)(p-r)&=0,\\ -\partial_t r-\Delta r-\chi q-P(\varphi^*)(p-r)&=0 \end{aligned}$$

in $Q$, with $\partial_{\mathbf n}p=\partial_{\mathbf n}q=\partial_{\mathbf n}r=0$ on $\partial\Omega\times(0,T)$ ($\partial_{\mathbf n}$ the outward normal derivative) and terminal data $(p+\beta q)(T)=b_2\big(\varphi^*(T)-\widehat\varphi_\Omega\big)$, $p(T)=0$, $r(T)=0$ in $\Omega$; here $p+\beta q\in H^1(0,T;H^1(\Omega)')$, $p,r\in H^1(0,T;L^2(\Omega))\cap C^0([0,T];H^1(\Omega))\cap L^2(0,T;H^2(\Omega))\cap L^\infty(Q)$ and $q\in L^\infty(0,T;L^2(\Omega))\cap L^2(0,T;H^1(\Omega))$.

**Theorem (first order and full sparsity).** If $\mathbf u^*$ is locally optimal with adjoint state $(p^*,q^*,r^*)$, there is $\boldsymbol\lambda^*\in\partial g(\mathbf u^*)$, $g(\mathbf u)=\int_Q(|u_1|+|u_2|)$, with

$$\int_Q\big(-hp^*+\kappa\lambda_1^*+b_3u_1^*\big)(u_1-u_1^*)+\int_Q\big(r^*+\kappa\lambda_2^*+b_3u_2^*\big)(u_2-u_2^*)\ge0\qquad\forall\,\mathbf u\in\mathcal U_{ad},$$

and, for a.e. $(x,t)\in Q$,

$$u_1^*(x,t)=0\iff|h(x,t)p^*(x,t)|\le\kappa,\qquad u_2^*(x,t)=0\iff|r^*(x,t)|\le\kappa .$$

**Theorem (second-order sufficient condition).** Let $\mathbf u^*$ satisfy the first-order conditions and define the critical cone

$$C_{\mathbf u^*}=\big\{\mathbf v\in C(\mathbf u^*):\ D\widehat J_1(\mathbf u^*)[\mathbf v]+\kappa\,g'(\mathbf u^*;\mathbf v)=0\big\},$$

where $C(\mathbf u^*)$ is the cone of feasible directions ($v_i\ge0$ where $u_i^*=\underline u_i$, $v_i\le0$ where $u_i^*=\overline u_i$) and $g'$ is the directional derivative of $g$. If

$$\widehat J_1''(\mathbf u^*)[\mathbf v,\mathbf v]>0\qquad\forall\,\mathbf v\in C_{\mathbf u^*}\setminus\{\mathbf 0\},$$

then there are $\varepsilon,\tau>0$ with the quadratic growth

$$\widehat J(\mathbf u)\ge\widehat J(\mathbf u^*)+\tau\|\mathbf u-\mathbf u^*\|_{L^2(Q)^2}^2\qquad\text{for all }\mathbf u\in\mathcal U_{ad},\ \|\mathbf u-\mathbf u^*\|_{L^2(Q)^2}<\varepsilon,$$

so $\mathbf u^*$ is a strict local minimizer in $L^2(Q)^2$.

## Expansion

The critical cone is small: pointwise, $v_1$ must vanish wherever $|-hp^*+b_3u_1^*|\neq\kappa$, and it carries sign restrictions at the bounds and where the sparsity switch is active; similarly for $v_2$ with $r^*$. The nonsmooth $L^1$ term contributes only through its convexity, so positivity of the second derivative of the smooth part on this cone suffices. The proof argues by contradiction with a sequence violating quadratic growth, normalizes the differences, and passes to the limit using that $\widehat J_1'$ is continuous along strongly convergent controls and weakly convergent directions (Corollary 4.1), that the part of $\widehat J_1''$ other than $b_3\|\mathbf v\|^2$ is too (Lemma 4.2, which takes $b_3 = 0$), and that $b_3\|\mathbf v_k\|^2$ is weakly lower semicontinuous ($\widehat J_1''$ itself is not weakly continuous when $b_3 > 0$: directions $\mathbf v_k \rightharpoonup 0$ with $\|\mathbf v_k\| = 1$ keep it at least $b_3$); the uniform separation of $\varphi$ from $\pm1$ keeps the logarithmic potential and its derivatives bounded, which is what makes the second-order analysis possible for a singular potential.

## Sources

- Jürgen Sprekels, Fredi Tröltzsch, "Second-Order Sufficient Conditions in the Sparse Optimal Control of a Phase Field Tumor Growth Model with Logarithmic Potential", ESAIM: Control, Optimisation and Calculus of Variations 30 (2024), 13, <https://doi.org/10.1051/cocv/2023084>. Published version of arXiv:2306.06389, cited next; locators there refer to the arXiv version.
- Jürgen Sprekels, Fredi Tröltzsch, "Second-order sufficient conditions in the sparse optimal control of a phase field tumor growth model with logarithmic potential", arXiv:2306.06389 (2023): problem (CP), Theorem on strong solutions (Section 2), adjoint system (3.1)–(3.14), necessary optimality condition and full-sparsity theorem (Sections 3.1–3.2), critical cone and second-order sufficient condition (Section 3.3), Corollary 4.1 and Lemma 4.2. <https://doi.org/10.48550/arXiv.2306.06389>
