# Neutral function-valued Fleming–Viot dual

**Definition (Ethier and Kurtz, 1998, Sections 1–2).** Let $E$ be a locally compact separable metric space, let $B$ generate a Feller semigroup with transition kernel $P_t(x,dy)$, and write $\mathcal B_b(E^m)$ for the bounded Borel functions on $E^m$. For each integer $m\ge 1$, the product semigroup acts on $g\in\mathcal B_b(E^m)$ by

$$T_m(t)g(x_1,\ldots,x_m)=\int_{E^m}g(y_1,\ldots,y_m)\prod_{r=1}^m P_t(x_r,dy_r).$$

For $1\le i<j\le m$, define $\Phi^{(m)}_{ij}g\in\mathcal B_b(E^{m-1})$ by inserting a copy of the $i$th argument into position $j$ before evaluating $g$:

$$(\Phi^{(m)}_{ij}g)(x_1,\ldots,x_{m-1})=g(x_1,\ldots,x_{j-1},x_i,x_j,\ldots,x_{m-1}).$$

Start with $n\ge 1$ and $\zeta_0=f\in\mathcal B_b(E^n)$. Let $M$ be the Kingman block count started at $n$: from $m\ge 2$ it jumps to $m-1$ at rate $\binom{m}{2}$, and $1$ is absorbing. Write $\tau_k$ for its $k$th jump time and set $\tau_0=0$. Conditional on the path of $M$, choose the pairs $(I_k,J_k)$ independently, each uniformly from the pairs $1\le i<j\le m$ at a jump from $m$ to $m-1$. At such a jump set

$$\zeta_{\tau_k}=\Phi^{(m)}_{I_kJ_k}\bigl(T_m(\tau_k-\tau_{k-1})\zeta_{\tau_{k-1}}\bigr),\qquad m=M_{\tau_k-}.$$

At time $t\ge 0$, let $\tau_k$ be the last jump time at or before $t$, using $\tau_0$ if there has been no jump. Set $\zeta_t=T_{M_t}(t-\tau_k)\zeta_{\tau_k}$. This rule also applies after absorption: the single remaining argument evolves under $T_1$.

## Depends on

- [Generator of Kingman's block-counting process](../../../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Coupling and ergodic theorems for Fleming–Viot processes*, Ann. Probab. 26(2) (1998), 533–561. Section 1, p. 535, sampling operators and equations (1.5)–(1.6); Section 2, pp. 536–537, opening jump rates and equations (2.1) and (2.4), specialized to zero selection and zero recombination. <https://doi.org/10.1214/aop/1022855643>
