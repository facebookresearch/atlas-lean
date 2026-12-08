# Free-boundary biofilm model and its local well-posedness

**Model.** A biofilm occupies `$0 \le z \le L(t)$` above a substratum at `$z = 0$`. Microbial species `$i \in J_f$` (for plasmid transfer: plasmid-free cells, plasmid carriers, conjugation-able donors, inert biomass, and so on) have volume fractions `$f_i(z, t) \ge 0$` with `$\sum_i f_i = 1$`, and dissolved substances `$j \in J_S$` (nutrients, metals, antibiotics) have concentrations `$S_j(z, t)$`. With growth rates `$r_{M,i}(f, S)$` and conversion terms `$R_i(z, f, S)$` (decay, conjugation, gene expression; possibly nonlocal in `$z$`) satisfying `$\sum_i R_i = 0$`, the model is

$$\partial_t f_i + \partial_z (u f_i) = r_{M,i}(f, S) + R_i(z, f, S), \qquad \partial_z u = \sum_{i \in J_f} r_{M,i}(f, S), \quad u(0, t) = 0,$$

$$\partial_t S_j - \partial_z\big(D_{S,j}\, \partial_z S_j\big) = r_{S,j}(f, S), \qquad \dot L(t) = u(L(t), t) - \sigma_d(L(t), t), \quad \sigma_d = \delta L^2,$$

(Equations 1, 2, 23, 27, 28), with initial fractions `$f_{i,0}$` on `$[0, L_0]$`, no-flux conditions for `$S_j$` at the substratum and Dirichlet data `$S_j^*(t)$` at the free boundary. The growth velocity `$u$` is obtained by summing the `$f_i$` equations, since `$\sum_i f_i \equiv 1$` and conversions do not create volume.

**Local existence and uniqueness (a generalized form of the source's Theorem 1).** Consider the model with zero detachment (`$\sigma_d \equiv 0$`, so `$\dot L = u(L, t)$`) and quasi-steady substrates (`$-\partial_z(D_{S,j}\,\partial_z S_j) = r_{S,j}(f, S)$` in place of the parabolic equations, the source's Eq. (34)). Write this system in Lagrangian coordinates along the characteristics `$z = c(z_0, t)$`, `$\partial_t c = u(c, t)$`, `$c(z_0, 0) = z_0 \in [0, L_0]$`, with unknowns `$c$`, `$\partial_{z_0} c$`, `$x_i(z_0, t) = f_i(c(z_0, t), t)$` and `$s_j(z_0, t)$`. The statement below concerns the transformed integral system.

Let `$J_f = \mathrm{Fin}\,n$` and `$J_S = \mathrm{Fin}\,m$` with `$n,m>0$`, and let `$L_0,T_0>0$`. Write `$a=z_0$`, `$J=\partial_a c$` and `$F(a,t)=(c(a,t),J(a,t),x(a,t),s(a,t))$`. The field `$F$` is represented on `$\mathbb R\times\mathbb R$`; all solution conditions and comparisons below are restricted to the indicated rectangles. Suppose the initial data `$f_{i,0}$` are continuous on `$[0,L_0]$`, satisfy `$f_{i,0}\ge0$` and `$\sum_i f_{i,0}=1$`, and the boundary data `$S_j^*(t)>0$` are continuous on `$[0,T_0]$`. Each `$D_j=D_{S,j}>0$` is constant. No initial substrate profile is prescribed.

Let the transformed conversion operator `$R_i(a,t,F(\cdot,t))$` be allowed to use the entire current spatial profile, and require `$\sum_i R_i(a,t,v)=0$` for every `$a\in[0,L_0]$`, `$t\in[0,T_0]$` and profile `$v:\mathbb R\to\mathbb R\times\mathbb R\times(\mathrm{Fin}\,n\to\mathbb R)\times(\mathrm{Fin}\,m\to\mathbb R)$`. Set

$$G_F(a,t)=\sum_i r_{M,i}(x(a,t),s(a,t)),\qquad A_F(a,t)=G_F(a,t)J(a,t),$$

$$B_{F,i}(a,t)=r_{M,i}(x(a,t),s(a,t))+R_i(a,t,F(\cdot,t))-x_i(a,t)G_F(a,t),$$

$$K_{F,j}(a,b,t)=\frac{J(b,t)\,r_{S,j}(x(a,t),s(a,t))\,J(a,t)}{D_j}.$$

Here `$K_{F,j}$` is the iterated-integral integrand, with both Jacobians. Real division by zero is defined as zero; the theorem assumes `$D_j>0$` and positive lifespan denominators.

Choose positive deviations `$b_c,b_J,b_x,b_s$`. On `$[0,L_0]\times[0,\tau]$`, a field is admissible when it is continuous and, at every `$(a,t)$` there,

$$|c(a,t)-a|\le b_c,\qquad |J(a,t)-1|\le b_J,$$

$$|x_i(a,t)-f_{i,0}(a)|\le b_x\quad\text{for every }i,\qquad |s_j(a,t)-S_j^*(t)|\le b_s\quad\text{for every }j.$$

For every `$\tau\in[0,T_0]$` and every admissible field, require `$A_F$` and each `$B_{F,i}$` to be continuous on `$[0,L_0]\times[0,\tau]$`, and each `$K_{F,j}$` to be continuous on `$[0,L_0]\times[0,L_0]\times[0,\tau]$`.

Suppose `$g_{\min},M_A,M_B>0$` and `$M_S,K_A,K_B,K_S\ge0$`. On every such admissible box require, for every `$t\in[0,\tau]$` and `$a,b\in[0,L_0]$`,

$$G_F(a,t)\ge g_{\min},\qquad |A_F(a,t)|\le M_A,\qquad |B_{F,i}(a,t)|\le M_B,\qquad |K_{F,j}(a,b,t)|\le M_S$$

for every species `$i$` and substrate `$j$`. For every pair of admissible fields `$F,H$`, every `$t\in[0,\tau]$` and every `$\varepsilon\ge0$`, if `$\operatorname{dist}(F(a,t),H(a,t))\le\varepsilon$` for all `$a\in[0,L_0]$`, require

$$|A_F(a,t)-A_H(a,t)|\le K_A\varepsilon,\qquad |B_{F,i}(a,t)-B_{H,i}(a,t)|\le K_B\varepsilon,$$

$$|K_{F,j}(a,b,t)-K_{H,j}(a,b,t)|\le K_S\varepsilon$$

for every `$a,b\in[0,L_0]$`, `$i$` and `$j$`. The distance is the product supremum metric on `$(c,J,x,s)$`; these profile estimates compare only reference points in `$[0,L_0]$`. The explicit spatial-smallness conditions are

$$\frac{L_0^2 M_S}{2}\le b_s,\qquad L_0^2 K_S<1.$$

Then the transformed system, of the form of the integral system (A11)–(A14) of the source's Appendix A with all conversion terms combined into `$R_i$`, written explicitly as

$$c(a,t)=a+\int_0^t\int_0^a A_F(\alpha,\theta)\,d\alpha\,d\theta,$$

$$J(a,t)=1+\int_0^t A_F(a,\theta)\,d\theta,$$

$$x_i(a,t)=f_{i,0}(a)+\int_0^t B_{F,i}(a,\theta)\,d\theta,$$

$$s_j(a,t)=S_j^*(t)+\int_a^{L_0}\int_0^b K_{F,j}(\alpha,b,t)\,d\alpha\,db,$$

has an admissible continuous solution `$(c,J,x,s)$` on `$[0,L_0]\times[0,T]$`, satisfying the integrand continuity requirements above, for the explicit time

$$T=\min\left\{T_0,\frac{b_x}{2M_B},\frac{b_c}{L_0M_A},\frac{b_J}{M_A}\right\}>0,\qquad T\le T_0.$$

The positive substrate integral corresponds to `$-D_j S_j''=r_{S,j}$`, no flux at zero and Dirichlet data at the moving surface. The solution also satisfies `$\partial_a c(a,t)=J(a,t)$` and `$\partial_t c(a,t)=\int_0^a A_F(\alpha,t)\,d\alpha$`, with derivatives taken within `$[0,L_0]$` and `$[0,T]$`, respectively, including endpoints. Any other admissible field satisfying the same integral equations and integrand continuity requirements equals this solution on `$[0,L_0]\times[0,T]$`. Extensions outside that rectangle are not compared.

## Expansion

Along characteristics the transport equations become ordinary differential equations in $t$ for each $z_0$, and without detachment the free boundary is simply $L(t) = c(L_0, t)$, which removes the moving domain. The quasi-steady substrate equations are converted to integral equations on the fixed interval. Detachment $\sigma_d = \delta L^2$ and parabolic substrates are used in the source's simulations but are not covered by Theorem 1. The full system then becomes a fixed-point problem $\mathcal{A}(c, \partial_{z_0} c, x, s) = (c, \partial_{z_0} c, x, s)$ on a closed ball of continuous functions around the initial data, and in the weighted sup-norm $\max e^{-\alpha t} |\cdot|$ with $\alpha$ large the Lipschitz hypotheses make $\mathcal{A}$ a contraction; the small time $T$ keeps iterates in the ball. The application in the paper models plasmid conjugation regulated by local recipient density and promoted by trace metals, and shows numerically that contaminants favour plasmid persistence.

## Sources

- J. Vincent, A. Tenore, M. R. Mattei, L. Frunzo, "Modelling plasmid-mediated horizontal gene transfer in biofilms", Bulletin of Mathematical Biology 86 (2024) 63, Equations (1)–(3), (23), (27)–(29), Theorem 1, <https://doi.org/10.1007/s11538-024-01289-x> (PMC11561024).
