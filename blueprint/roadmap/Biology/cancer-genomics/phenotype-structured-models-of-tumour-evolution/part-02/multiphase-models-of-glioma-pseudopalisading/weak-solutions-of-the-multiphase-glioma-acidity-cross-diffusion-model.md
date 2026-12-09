# Weak solutions of the multiphase glioma–acidity cross-diffusion model

Let `$u_c$` and `$u_m$` be the volume fractions of glioma cells and normal tissue, `$u_n=1-u_c-u_m$` that of necrotic matter, and `$h$` the proton concentration. With

$$
\tau_c=\alpha_cu_c+g(h),\quad g(h)=\frac{\chi h}{1+h/h_{\max}},\qquad \tau_m=\alpha_m(1+\theta u_c)u_m ,
$$

the reaction–cross-diffusion system is

$$
\begin{aligned}
\partial_tu_c&=\nabla\cdot\big(a_{cc}\nabla(u_c\tau_c)+a_{cm}\nabla(u_m\tau_m)-J_{\rm sum}u_c\big)+f_c,\\
\partial_tu_m&=\nabla\cdot\big(a_{mc}\nabla(u_c\tau_c)+a_{mm}\nabla(u_m\tau_m)-J_{\rm sum}u_m\big)+f_m,\qquad
\partial_th=D_h\Delta h+f_h,
\end{aligned}
$$

where `$a_{ij}=D_{ij}/(K_{cm}K_{cn}u_c+K_{cm}K_{mn}u_m+K_{cn}K_{mn}u_n)$` with `$D_{cc}=(K_{cm}u_c+K_{mn}(1-u_c))(1-u_c)+(K_{cn}-K_{cm})u_cu_m$`, `$D_{cm}=-(K_{cm}u_c+K_{mn}(1-u_c))u_c-(K_{cn}-K_{cm})u_c(1-u_m)$`, `$D_{mc}=-(K_{cm}u_m+K_{cn}(1-u_m))u_m-(K_{mn}-K_{cm})u_m(1-u_c)$`, `$D_{mm}=(K_{cm}u_m+K_{cn}(1-u_m))(1-u_m)+(K_{mn}-K_{cm})u_cu_m$`, `$\varepsilon_c=K_{cn}/K_{cm}-1$`, `$\varepsilon_m=K_{mn}/K_{cm}-1$`, and `$J_{\rm sum}$` is a given total flux. The reaction terms are evaluated at `$(u_c,u_m,h)$`.

**Theorem.** Let `$N$` be a natural number. Let `$K_{cm},K_{cn},K_{mn},\alpha_c,\alpha_m,\theta,h_{\max},\chi,D_h>0$` with `$K_{cm}\le K_{cn}\le K_{mn}$`, and suppose that `$Q_1(y)>0$` and `$Q_2(y)>0$` for every `$y\in[0,1]$`, where

$$
\begin{aligned}
Q_1(y)={}&4\alpha_m(1+\varepsilon_c(1-y))
 \big(4\alpha_c(1+\varepsilon_m)-2\theta\alpha_m y^2\varepsilon_m\big)\\
&-\alpha_m^2y^2\big(\theta(1+\varepsilon_c(1-y))-2\varepsilon_m\big)^2,\\
Q_2(y)={}&4\alpha_m(1+\theta y)(1+\varepsilon_c y)
 \big(4\alpha_c(1+\varepsilon_m(1-y))-2\theta\alpha_m(1-y)^2\varepsilon_m\big)\\
&-\big(-2\alpha_c y\varepsilon_c+\theta\alpha_m(1-y)(1+\varepsilon_c y)
 -2\alpha_m(1-y)(1+\theta y)\varepsilon_m\big)^2.
\end{aligned}
$$

Let `$\Omega\subseteq\mathbb R^N$` be open, connected and bounded, with Lipschitz boundary: for every boundary point `$x$` of `$\Omega$` there are `$r>0$`, a unit vector `$e$` and a Lipschitz function `$\gamma:\mathbb R^N\to\mathbb R$` with `$\Omega\cap B(x,r)=\{y\in B(x,r):\langle y,e\rangle<\gamma(y-\langle y,e\rangle e)\}$`. Let `$\overline{\mathcal D}=\{(u_c,u_m,h):u_c,u_m\ge0,\ u_c+u_m\le1,\ h\ge0\}$`, and let `$f_c,f_m,f_h:\mathbb R^3\to\mathbb R$` be Lipschitz on `$\overline{\mathcal D}$` and satisfy, on `$\overline{\mathcal D}$`, `$f_c\ge0$` where `$u_c=0$`, `$f_m\ge0$` where `$u_m=0$`, `$f_c+f_m\le0$` where `$u_c+u_m=1$`, and `$f_h\ge0$` where `$h=0$`. Let every component of `$J_{\rm sum}$` lie in `$L^2((0,T)\times\Omega)$` for every `$T>0$`, and for almost every `$t>0$` let every component of `$J_{\rm sum}(t)$` lie in `$L^2(\Omega)$` with `$\int_\Omega J_{\rm sum}(t)\cdot\nabla\varphi\,dx=0$` for every `$\varphi\in L^2(\Omega)$` whose weak partial derivatives on `$\Omega$` lie in `$L^2(\Omega)$`. Let `$u_{c0},u_{m0}\in L^\infty(\Omega)$` and `$h_0\in L^2(\Omega)$` take values in `$\overline{\mathcal D}$` almost everywhere on `$\Omega$`.

Then there are functions `$u_c,u_m,h$` of `$(t,x)$`, with gradient witnesses `$Du_c,Du_m,Dh$`, such that:

1. `$(u_c,u_m,h)(t,x)\in\overline{\mathcal D}$` for almost every `$(t,x)\in(0,\infty)\times\Omega$`;
2. for every `$T>0$`, `$u_c$`, `$u_m$`, `$h$` and every component of `$Du_c$`, `$Du_m$`, `$Dh$` lie in `$L^2((0,T)\times\Omega)$`;
3. for almost every `$t>0$`, each of `$u_c(t)$`, `$u_m(t)$`, `$h(t)$` lies in `$L^2(\Omega)$`, and the `$i$`-th component of its gradient witness at `$t$` lies in `$L^2(\Omega)$` and is its weak partial derivative `$\partial_i$` on `$\Omega$`;
4. for every `$\varphi\in L^2(\Omega)$` whose weak partial derivatives `$D\varphi_i$` on `$\Omega$` lie in `$L^2(\Omega)$` and every smooth compactly supported `$\psi:\mathbb R\to\mathbb R$`,
   `$-\int_0^\infty\psi'(t)\int_\Omega u_c(t)\varphi\,dx\,dt-\psi(0)\int_\Omega u_{c0}\varphi\,dx=\int_0^\infty\psi(t)\big(-\int_\Omega\sum_iF_c(t)_iD\varphi_i\,dx+\int_\Omega f_c(u_c,u_m,h)(t)\varphi\,dx\big)\,dt$`,
   where `$F_c=a_{cc}P_c+a_{cm}P_m-J_{\rm sum}u_c$` with `$P_c=(2\alpha_cu_c+g(h))Du_c+u_cg'(h)Dh$`, `$P_m=\theta\alpha_mu_m^2Du_c+2\alpha_m(1+\theta u_c)u_mDu_m$` and `$g'(h)=\chi/(1+h/h_{\max})^2$`; the same holds for `$u_m$` with `$F_m=a_{mc}P_c+a_{mm}P_m-J_{\rm sum}u_m$`, `$f_m$` and `$u_{m0}$`, and for `$h$` with flux `$D_hDh$`, `$f_h$` and `$h_0$`;
5. for each `$u\in\{u_c,u_m,h\}$` and every `$T>0$` there is `$c\in L^2(0,T)$` with `$\big|\int_0^T\psi'(t)\int_\Omega u(t)\varphi\,dx\,dt\big|\le\int_0^T|\psi(t)|\,c(t)\,\|\varphi\|_{H^1}\,dt$` for every smooth `$\psi:\mathbb R\to\mathbb R$` whose support is compact and contained in `$(0,T)$` and every `$\varphi$` as in item 4, where `$\|\varphi\|_{H^1}=\big(\int_\Omega\varphi^2+\sum_i\int_\Omega D\varphi_i^2\big)^{1/2}$`: the time derivatives lie in `$L^2_{\rm loc}([0,\infty);H^1(\Omega)')$`;
6. `$\int_\Omega(u(t)-u_0)^2\,dx\to0$` as `$t\to0^+$` outside a null set of times, for `$(u,u_0)$` equal to `$(u_c,u_{c0})$`, `$(u_m,u_{m0})$` and `$(h,h_0)$`: the initial data are taken in `$L^2(\Omega)$`.

Integrals are Lebesgue integrals, taken to be `$0$` when the integrand is not integrable.

## Sources

- Pawan Kumar, Christina Surulescu, Anna Zhigun, "Multiphase modelling of glioma pseudopalisading under acidosis", arXiv:2106.15241 (2021), Section 3 (mass and momentum balances, choices of $\tau_c,\tau_m$, Lemma 3.3, model and Remarks 3.4–3.6), Section 4 (positivity conditions, Lemma 4.2, Theorem 4.3), Section 5 (numerical study), <https://doi.org/10.48550/arXiv.2106.15241>.
