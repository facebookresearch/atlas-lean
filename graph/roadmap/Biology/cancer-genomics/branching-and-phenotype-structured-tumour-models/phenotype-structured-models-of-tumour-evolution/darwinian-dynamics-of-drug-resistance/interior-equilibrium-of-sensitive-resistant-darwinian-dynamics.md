# Interior equilibrium of sensitive–resistant Darwinian dynamics

**Model.** Sensitive cells $x_S$, resistant cells $x_R$ and the resistance strategy $u_R\ge 0$ of resistant cells (sensitive cells have $u_S=0$) evolve as

$$\dot x_S=x_S\Big[r_{\max}\Big(1-\tfrac{\alpha_{SS}x_S+\alpha_{SR}x_R}{K}\Big)-d-\tfrac mk\Big],\qquad \dot x_R=x_R\,G(v,u,x,m)\big|_{v=u_R},\qquad \dot u_R=\sigma\,\partial_vG(v,u,x,m)\big|_{v=u_R},$$

with fitness-generating function $G(v,u,x,m)=r_{\max}e^{-gv}\big(1-\tfrac{\alpha_{RS}x_S+\alpha_{RR}x_R}{K}\big)-d-\tfrac{m}{k+bv}$. Here $r_{\max}>0$ is the maximal growth rate, $K>0$ the carrying capacity, $d>0$ the death rate, $g>0$ the cost of resistance, $b>0$ its benefit, $k\ge 1$ innate resistance, $m\ge 0$ the drug dose, $\sigma>0$ the evolutionary speed and $\alpha_{ij}>0$ competition coefficients. Write $c_S(m)=r_{\max}-d-m/k$, $c_R(u,m)=r_{\max}e^{-gu}-d-m/(k+bu)$, $c_{SS}=r_{\max}/K$, $c_{RR}(u)=r_{\max}e^{-gu}/K$ and $D=\alpha_{SS}\alpha_{RR}-\alpha_{SR}\alpha_{RS}$.

**Singular resistance level.** At every state $(x_S,x_R,u_R)$ with $\dot x_R=0$, $x_R>0$ and $u_R\ge 0$, for example an equilibrium with $x_R>0$ and $u_R\ge 0$, one has $G(u_R,u,x,m)=0$, and the derivative $\partial_v G$ evaluated at $v=u_R$ vanishes if and only if $\Xi(u_R,m)=0$, where

$$\Xi(u,m)=-gd-\frac{gm}{k+bu}+\frac{bm}{(k+bu)^2},\qquad u_R^*(m)=-\frac kb+\frac{-mg+\sqrt{m^2g^2+4mgdb}}{2bdg}.$$

**Lemma 1.** For every $u\ge 0$, $\Xi(u,m)(k+bu)^2=-gb\,(u-u_R^*)\big(d(2k+bu+bu_R^*)+m\big)$, so $\Xi(u,m)>0$ if $u<u_R^*$ and $\Xi(u,m)<0$ if $u>u_R^*$; $u_R^*>0$ iff $k^2dg+kmg<mb$. The singular resistance level also satisfies $k+bu_R^*<2b/g$.

**Interior equilibrium.** An interior equilibrium $(x_S^*,x_R^*,u_R)$, one with $x_S^*>0$, $x_R^*>0$ and $u_R\ge0$, has $u_R=u_R^*$ and exists only if $c_S(m)>0$, whatever the sign of $D$. If $D\neq 0$, it has

$$x_R^*=\frac{\alpha_{SS}c_R(u_R^*,m)/c_{RR}(u_R^*)-\alpha_{RS}c_S(m)/c_{SS}}{D},\qquad x_S^*=\frac{\alpha_{RR}c_S(m)/c_{SS}-\alpha_{SR}c_R(u_R^*,m)/c_{RR}(u_R^*)}{D}.$$

**Theorem 1.** At an interior equilibrium the vector field has a Jacobian matrix $J$ (its Fréchet derivative there), whose eigenvalues are

$$\lambda_{1,2}=\tfrac12\Big(-\big(c_{RR}\alpha_{RR}x_R^*+c_{SS}\alpha_{SS}x_S^*\big)\pm\sqrt{\big(c_{RR}\alpha_{RR}x_R^*+c_{SS}\alpha_{SS}x_S^*\big)^2-4c_{SS}c_{RR}x_S^*x_R^*D}\Big),\qquad \lambda_3=\frac{\sigma bm\,\big(g(k+bu_R^*)-2b\big)}{(k+bu_R^*)^3},$$

where $c_{RR}$ denotes $c_{RR}(u_R^*)$. Either complex square root gives the same pair $\lambda_{1,2}$. At an interior equilibrium $\lambda_3<0$. If $D>0$, the Jacobian $J$ is Hurwitz: all its eigenvalues have strictly negative real part. If $D<0$, $J$ has a strictly positive real eigenvalue.

## Expansion

Because $\partial_vG=0$ at an equilibrium, the $u_R$-column of the Jacobian has a single nonzero entry $\sigma\partial^2_vG$, so the spectrum splits into the $2\times 2$ Lotka–Volterra block and $\lambda_3$. The block has negative trace and determinant $c_{SS}c_{RR}x_S^*x_R^*D$, giving the dichotomy in $D$. Using $G=0$ to eliminate $e^{-gu}$ from $\partial_v^2G$ gives the closed form of $\lambda_3$; with $y=k+bu_R^*$ solving $gdy^2+gmy-bm=0$, one checks $2b/g-y=\big(4bd+gm-\sqrt{g^2m^2+4gbdm}\big)/(2dg)>0$ since $(4bd+gm)^2>g^2m^2+4gbdm$. The existence argument shows that $c_S(m)\le 0$ would force both competition ratios to contradict the sign of $D$. Biologically, the singular strategy depends only on cost, benefit, death rate and dose, not on competition, and the interior (coexistence) state is stable exactly when intraspecific competition dominates interspecific competition.

## Comparison with the source

Table 1 of the source gives $r_{\max}$, $K$ and $d$ as nonnegative; the statement takes them positive, since $u_R^*(m)$ divides by $2bdg$, $c_{SS}$ and $c_{RR}(u)$ divide by $K$, and the formulas for $x_R^*$ and $x_S^*$ divide by $c_{SS}$ and $c_{RR}(u_R^*)$. Without $r_{\max}>0$ the condition $c_S(m)>0$ fails: for $r_{\max}=-1$, $K=d=g=k=\sigma=1$, $m=2$, $b=4$, $\alpha_{SS}=\alpha_{RR}=1$ and $\alpha_{SR}=\alpha_{RS}=1/2$, the state with $x_R=\tfrac43\big(2e^{1/4}-1\big)$, $x_S=4-x_R/2$ and $u_R=1/4$ is an interior equilibrium with $c_S(m)=-4$. Lemma 1 is stated on the strategy range $u\ge 0$ of the model (Table 1 of the source); below the pole $u=-k/b$ its sign rule fails, as for $g=d=k=1$, $m=2$ and $b=4$, where $u_R^*=1/4$ and $\Xi(-2,2)=-27/49<0$. The source's existence argument for $c_S(m)>0$ treats $D>0$ and $D<0$, and states that $D=0$ implies no interior equilibrium (Section 4.1.1). The condition $c_S(m)>0$ holds for every $D$: by system (6) of the source, $\dot x_S=x_S\big(c_S(m)-c_{SS}(\alpha_{SS}x_S+\alpha_{SR}x_R)\big)$, so $\dot x_S=0$ with $x_S^*>0$ gives $c_S(m)=c_{SS}(\alpha_{SS}x_S^*+\alpha_{SR}x_R^*)>0$. And $D=0$ does not exclude interior equilibria: for $r_{\max}=10$, $K=d=g=k=\sigma=1$, $m=2$, $b=4$, $\alpha_{SS}=\alpha_{SR}=1$ and $\alpha_{RS}=\alpha_{RR}=\tfrac{10}{7}\big(1-e^{1/4}/5\big)>0$, one has $D=0$ and $u_R^*=1/4$, and every state $(x_S,x_R,1/4)$ with $x_S,x_R>0$ and $x_S+x_R=7/10$ is an equilibrium: there $c_S(m)=7=c_{SS}(\alpha_{SS}x_S+\alpha_{SR}x_R)$ and $r_{\max}e^{-gu_R}\big(1-\tfrac{\alpha_{RS}x_S+\alpha_{RR}x_R}{K}\big)=2$, so $G=2-d-m/2=0$ and $\partial_vG=-2g+bm/4=0$.

## Sources

- Satouri M, Rezaei J, Staňková K, "Stability of the Darwinian Dynamics: Effect of Intraspecific Competition and Human Intervention" (2025), system (4)-(6), equations (8)-(18), Lemma 1 and Theorem 1, <https://doi.org/10.1007/s13235-025-00629-3>, PMCID PMC12460579.
