# Generalized Dyck paths

Let $S=\{(r_1,s_1),\dots,(r_k,s_k)\}\subset\mathbb Z^2$ be a finite set of $k\ge1$ distinct steps with $r_j>0$ for every $j$ and $\min_js_j<0<\max_js_j$. A **generalized Dyck path** with steps in $S$ is a finite sequence $(\sigma_1,\dots,\sigma_\ell)$ of elements of $S$, of any length $\ell\ge0$ (the empty sequence included), such that every partial sum $\sigma_1+\cdots+\sigma_i$, $1\le i\le\ell$, has nonnegative second coordinate. Its endpoint is $\sigma_1+\cdots+\sigma_\ell\in\mathbb N^2$, the empty path having endpoint $(0,0)$.

The **endpoint generating function** is

$$F_S(x,y)=\sum_{(\sigma_1,\dots,\sigma_\ell)}x^{e_1}y^{e_2}\in\mathbb Z[[x,y]],$$

summed over all generalized Dyck paths with steps in $S$, where $(e_1,e_2)$ is the endpoint.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, paragraph on Dyck, Motzkin, Schröder and generalized Dyck paths, printed p. 54. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
