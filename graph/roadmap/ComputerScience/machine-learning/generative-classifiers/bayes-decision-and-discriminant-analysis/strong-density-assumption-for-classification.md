# Strong density assumption for classification

**Definition (Audibert–Tsybakov, Definition 2.2).** Fix a dimension $d\ge1$, a compact set $C\subseteq\mathbb R^d$, constants $c_0,r_0>0$, and density bounds $0<\mu_{\min}<\mu_{\max}<\infty$. A feature law $P_X$ satisfies the strong density assumption if it is supported on a compact set $A\subseteq C$ and has a Lebesgue density $\mu$ with $\mu_{\min}\le\mu(x)\le\mu_{\max}$ for $x\in A$ and $\mu(x)=0$ outside $A$. The set $A$ must also be $(c_0,r_0)$-regular: with $\lambda$ denoting Lebesgue measure and $B(x,r)$ the Euclidean ball of radius $r$ centered at $x$,

$$
\lambda(A\cap B(x,r))\ge c_0\lambda(B(x,r))
\qquad\text{for every }x\in A\text{ and }0<r\le r_0.
$$

## Sources

- J.-Y. Audibert and A. B. Tsybakov, *Fast learning rates for plug-in classifiers*, Annals of Statistics 35(2) (2007), Section 2, equation (2.1) and Definition 2.2, p. 613. <https://doi.org/10.1214/009053606000001217>
