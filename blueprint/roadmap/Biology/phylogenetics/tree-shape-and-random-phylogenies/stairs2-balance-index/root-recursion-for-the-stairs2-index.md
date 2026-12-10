# Root recursion for the stairs2 index

This page asks how the stairs2 index of a rooted binary tree relates to the stairs2 indices of the two subtrees at its root. The answer lets the index be computed recursively.

For a rooted binary tree $T$ with $n$ leaves, let $\mathring V(T)$ be its set of inner vertices, and for $v\in\mathring V(T)$ let $n_{v_1},n_{v_2}$ be the leaf numbers of the two maximal pending subtrees rooted at the children of $v$. The stairs2 index is $\mathrm{st}_2(T)=0$ if $n\in\{0,1\}$ and, for $n\ge2$,

$$\mathrm{st}_2(T)=\frac{1}{n-1}\sum_{v\in\mathring V(T)}\frac{\min\{n_{v_1},n_{v_2}\}}{\max\{n_{v_1},n_{v_2}\}},$$

the mean ratio of smaller to larger subtree size over the $n-1$ inner vertices. A tree with $n=0$ leaves is the empty tree on zero vertices. For $n\ge2$, the standard decomposition $T=(T_1,T_2)$ splits $T$ at its root into the two maximal pending subtrees $T_1$ and $T_2$ rooted at the children of the root, and $n_1$ and $n_2$ are their leaf numbers.

**Lemma (root recursion).** If $n\ge2$ and $T=(T_1,T_2)$ is the standard decomposition at the root with $n_1\ge n_2$ leaves, then

$$\mathrm{st}_2(T)=\frac{(n_1-1)\,\mathrm{st}_2(T_1)+(n_2-1)\,\mathrm{st}_2(T_2)+\dfrac{n_2}{n_1}}{n_1+n_2-1},$$

with the convention that the formula also holds when $T_2$ is empty ($n_2=0$, $\mathrm{st}_2(T_2)=0$).

## Proof sketch

The inner vertices of $T$ are the root together with the inner vertices of $T_1$ and $T_2$, of which there are $n_1-1$ and $n_2-1$; the root contributes the ratio $n_2/n_1$. Multiplying each subtree index by its number of inner vertices recovers its sum of ratios, and dividing by $n-1=n_1+n_2-1$ gives the recursion.

## Sources

- Bryan Currie and Kristina Wicke, "On the maximum value of the stairs2 index", *Advances in Applied Mathematics* 159 (2024), 102732, <https://doi.org/10.1016/j.aam.2024.102732>. Preprint version: arXiv:2401.08838 (2024), Section 3, Lemma 1 and the Remark after it, <https://doi.org/10.48550/arXiv.2401.08838>.
