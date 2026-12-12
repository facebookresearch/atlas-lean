# HPA axis model with glucocorticoid receptor dynamics

**Definition.** Fix positive production constants $K_c,K_a,K_o,K_r,K_{cr}$, positive degradation constants $K_{cd},K_{ad},K_{od},K_{rd}$, positive inhibition constants $K_{i1},K_{i2}$, a positive dimer affinity $K$ and an external stress $F\ge0$. Functions $C,A,O,R$ of time, the concentrations of CRH, ACTH, cortisol and pituitary glucocorticoid receptor, solve the model when, for every $T\ge0$, $C(T),A(T),O(T),R(T)\ge0$ (initial data at $T=0$ included) and

$$\frac{dC}{dT}=\frac{K_c+F}{1+O/K_{i1}}-K_{cd}C,\qquad \frac{dA}{dT}=\frac{K_aC}{1+OR/K_{i2}}-K_{ad}A,$$

$$\frac{dR}{dT}=\frac{K_r\,(OR)^2}{K+(OR)^2}+K_{cr}-K_{rd}R,\qquad \frac{dO}{dT}=K_oA-K_{od}O .$$

## Sources

- S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon, "Inclusion of the glucocorticoid receptor in a hypothalamic pituitary adrenal axis model reveals bistability", *Theoretical Biology and Medical Modelling* 4(1) (2007) 8, <https://doi.org/10.1186/1742-4682-4-8>; open-access published version: Model, Eq (1) (the linear-inhibition form) and Eqs (2)–(4) (the model without the receptor), Eqs (5)–(8), the quasi-equilibrium assumptions for receptor binding and dimerization, the scaled variables and Eqs (9)–(12); Steady States (one or three positive steady states).
