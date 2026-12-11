# Path Sum split

If $q\lt n$, split the path sum over the same finite epochs and history
by the terminal lineage count. For any real terminal payoff $K$, writing $A_K(q)$ for the
path sum starting at merger $q$ and $J_\ell(a)=\mathbf{1}_{n-a=\ell}$, one has

$$A_K(q)=\sum_{\ell=1}^n A_{J_\ell}(q) K(n-\ell).$$
