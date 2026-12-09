# Lyapunov-like functions and boundedness of spatially discretized reaction-diffusion systems

**Setting.** Divide $[0,1]$ into $n$ compartments of width $h=1/n$. Two species with concentrations $\mathbf{u}=(u_1,\dots,u_n)$ and $\mathbf{v}=(v_1,\dots,v_n)$ react within each compartment and diffuse between neighbors:

$$\dot{\mathbf{u}}=\gamma\,\mathbf{f}(\mathbf{u},\mathbf{v})+\frac{1}{h^2}D\mathbf{u},\qquad \dot{\mathbf{v}}=\gamma\,\mathbf{g}(\mathbf{u},\mathbf{v})+\frac{d}{h^2}D\mathbf{v},$$

where $(\mathbf{f})_i=f(u_i,v_i)$ and $(\mathbf{g})_i=g(u_i,v_i)$, and $D$ is the tridiagonal second-difference matrix with homogeneous Neumann ends (rows $(-1,1)$, $(1,-2,1)$, $(1,-1)$). The constants are $\gamma,d>0$, the functions $f,g$ are $C^1$, $f(0,v)\ge0$ and $g(u,0)\ge0$, and the initial data are nonnegative. Write $\|(u,v)\|=u+v$ for the total concentration.

**Lyapunov-like function (LLF).** A $C^2$ function $W:\mathbb{R}_{\ge0}^2\to\mathbb{R}_{\ge0}$ is an LLF for the reactions if:

- (P1) there is $\underline{K}>0$ with $\nabla W(u,v)\cdot(f(u,v),g(u,v))\le0$ whenever $\|(u,v)\|\ge\underline{K}$;
- (P2) $\partial_{uu}W>0$, $\partial_{vv}W>0$ and $\partial_{uv}W\ge0$ on $\mathbb{R}_{\ge0}^2$;
- (P3) $W(u,v)\to\infty$ as $\|(u,v)\|\to\infty$;
- (P4) level-set tangents do not become vertical or horizontal at infinity: there are constants $\underline u, \underline v \ge 0$ such that $\partial_uW(u,v) > 0$ for all $u \ge \underline u$ and $v\ge0$, $\partial_vW(u,v) > 0$ for all $u\ge0$ and $v \ge \underline v$, $\sup_{v\ge\underline{v}}|\partial_uW/\partial_vW|<\infty$ for each $u\ge0$, and $\sup_{u\ge\underline{u}}|\partial_vW/\partial_uW|<\infty$ for each $v\ge0$; the finite bounds may depend on the fixed coordinate;
- (P5) for each $v$, either $\lim_{u\to\infty}\partial_uW(u,v)=\infty$, or this limit is finite and $\lim_{u\to\infty}\partial_{uv}W(u,v)$ exists and is finite; the same holds with the roles of $u$ and $v$ exchanged.

**Theorem (boundedness).** If the reactions admit an LLF, then there is $B>0$ such that $\|(u_i(t),v_i(t))\|\le B$ for every compartment $i$ and all $t\ge0$. In particular, solutions exist globally.

## Remarks

The source's claims beyond the statement above.

- Wentz–Bortz, arXiv:1903.09680v3, Corollary 2.1: "Suppose $W : \mathbb{R}_{\ge 0}^2 \to \mathbb{R}_{\ge 0}$ is twice continuously differentiable. If $W$ satisfies (P2), the following property holds: … If, in addition, $W$ satisfies (P3), then the following properties also hold: (C2) There exists constants $\underline{u}$ and $\underline{v}$ such that $\partial_u W(u, v) > 0$ for all $u \ge \underline{u}$ and $\partial_v W(u, v) > 0$ for all $v \ge \underline{v}$."
- Wentz–Bortz, arXiv:1903.09680v3, Corollary 4.1: "Let $W: \mathbb{R}_{\ge 0}^2 \to \mathbb{R}_{\ge 0}$ by [sic] a Lyapunov function for the reactions $f(u, v)$ and $g(u, v)$. If, in addition $W$ is additively separable (i.e., $W(u, v) = w_1(u) + w_2(v)$) and satisfies (P2), then $W$ is a LLF."
- Wentz–Bortz, arXiv:1903.09680v3, Corollary 4.2: "Consider the system given by (2.2). If for any $v \ge 0$ the following conditions are satisfied, $\liminf_{u \to \infty} f(u, v) > 0, \qquad \lim_{u \to \infty} \left| \frac{f(u, v)}{g(u, v)} \right| = \infty$, then there does not exist an LLF for the system. Analogously, if for any $u \ge 0$ the following conditions are satisfied, $\liminf_{v \to \infty} g(u, v) > 0, \qquad \lim_{v \to \infty} \left| \frac{g(u, v)}{f(u, v)} \right| = \infty$, then there does not exist an LLF for the system."
- Wentz–Bortz, arXiv:1903.09680v3, Section 4.2, for the reactions $f(u, v) = a - u + u^2 v$, $g(u, v) = b - u^2 v$ (4.4): "Let's consider the following LLF candidate $W(u, v) = u + 2v + \frac{c}{u+1} + \frac{1}{v+1}$ where $c > 0$ is a constant that depends on the parameters $a$ and $b$. This function has the desired properties, (P1)–(P5) (see Appendix B.2 for proofs). Therefore, by Theorem 3.11, the discretized system given by (2.2) is bounded for all time."
- Wentz–Bortz, arXiv:1903.09680v3, Section 4.2, for the reactions $f(u, v) = u(a_1 - b_1 u + c_1 v)$, $g(u, v) = v(a_2 + b_2 u - c_2 v)$ (4.6): "For strong mutualism we require $b_2c_1 > b_1c_2$. … A LLF does not exist for this system (see Appendix B.3 for proof)".
- Wentz–Bortz, arXiv:1903.09680v3, Section 4.2, for the reactions $f(u, v) = uv(u - v)(u + 1) - \delta u$, $g(u, v) = uv(v - u)(v + 1) - \delta v$ (4.7): "For this system the conditions of Corollary 4.2 are satisfied and therefore an LLF does not exist (see Appendix B.3). Again however, this does not imply that the system is unbounded. Simulations of the two compartment system suggest that the system becomes unbounded as $t \to \infty$ (Figure 5, right panel), and in Appendix B.4 we prove this result for small $\delta$."

## Sources

- Jacqueline M. Wentz and David M. Bortz, "Boundedness of a Class of Spatially Discrete Reaction-Diffusion Systems", SIAM Journal on Applied Mathematics 81 (2021), 1870–1892, <https://doi.org/10.1137/20m131850x>; numbering as in arXiv:1903.09680: Section 2 (definition of the Lyapunov-like function, properties (P1)–(P5) and secondary properties (C1)–(C5)), Section 3 (main boundedness theorem), Section 4 (corollaries on Lyapunov functions that are LLFs and on nonexistence of LLFs; Schnakenberg, mutualistic and Weinberger examples), with proofs in the appendices.
