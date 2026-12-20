# Fisher speed equals the variance in fitness

Let the $n\ge 1$ types form a measurable space in which each singleton is measurable. Write $P_i(s)$ for the real population of type $i$ at real time $s$. For a positive population vector $P$ and arbitrary fitness functions $f_i:\mathbb R^n\to\mathbb R$, set

$$p_i=\frac{P_i}{\sum_j P_j},\qquad \bar f=\sum_i p_i f_i(P),\qquad \operatorname{Var}_p(f(P))=\sum_i p_i\bigl(f_i(P)-\bar f\bigr)^2.$$

As in the [partial-change theorem](partial-change-theorem-for-lotka-volterra-replicators.md), fix a time $t$ at which each $P_i(t)>0$ and each $P_i$ has derivative $\dot P_i(t)=f_i(P(t))P_i(t)$. Then $p_i(t)>0$ for every $i$, $\sum_i p_i(t)=1$ and $\sum_i\dot p_i(t)=0$.

On the interior of the simplex, the Fisher (Shahshahani) metric is $g_p(v,w)=\sum_i v_i w_i/p_i$ for tangent vectors satisfying $\sum_i v_i=\sum_i w_i=0$. The squared Fisher speed equals the variance in fitness:

$$g_{p(t)}(\dot p(t),\dot p(t))=\sum_i\frac{\dot p_i(t)^2}{p_i(t)}=\operatorname{Var}_{p(t)}(f(P(t))).$$

For the second-order statement, suppose each $f_i$ is continuous on $[0,\infty)^n$ and the positivity and differential equations above hold throughout a neighbourhood of $t_0$. For $s$ near $t_0$, let $I(s)$ be the real-valued [Kullback–Leibler divergence](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/to-real-kl-div-eq-sum.md) of the measure with masses $\max(p_i(s),0)$ relative to the one with masses $p_i(t_0)$. Then $I$ is differentiable near $t_0$ and there satisfies

$$I(s)=\sum_i p_i(s)\ln\frac{p_i(s)}{p_i(t_0)}.$$

At $t_0$ its first derivative vanishes and its second derivative is the squared Fisher speed:

$$I'(t_0)=0,\qquad I''(t_0)=\sum_i\frac{\dot p_i(t_0)^2}{p_i(t_0)}=\operatorname{Var}_{p(t_0)}(f(P(t_0))).$$

The speed identity alone requires no continuity of the fitness functions. For any autonomous system $\dot P_i=F_i(P)$ with $F_i:\mathbb R^n\to\mathbb R$, it holds at every time $t$ where all populations are positive and have the indicated derivatives, with fitness values $f_i(P(t))=F_i(P(t))/P_i(t)$.

## Sources

- J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021) 1436, <https://doi.org/10.3390/e23111436>, PMCID PMC8624378. Section 3, Theorem 2 (not read; unverified).
