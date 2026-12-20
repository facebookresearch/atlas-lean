# Upper Bound succ eq add bottom band

Fix natural numbers `n` and `k`. Write $U_{n,k}$ for the upper integral recursion (2)
and $U_{n,k,0}(x)=U_{n,k}(\max\{1,\min\{x,n\}\})$ for its clamped bottom band.
For every real $1\le\rho\le n$,

$$U_{n,k+1}(\rho)=U_{n,k,0}(\rho)+\int_1^\rho U_{n,k,0}(\rho/r)\,dr.$$

## Sources

- Heskes, Eisinga and Breitling (2014), Eq. (7), with $\Delta=1$: their recursion for the piece $\tilde G_{k+1,k+1}$ on $[1,n)$; the endpoint $\rho=n$ is derived here.
