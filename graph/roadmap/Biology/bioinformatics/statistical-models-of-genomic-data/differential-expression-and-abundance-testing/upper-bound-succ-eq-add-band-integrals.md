# Upper Bound succ eq add band integrals

Fix natural numbers `n`, `k` and `p` with $n\ge1$, and a real threshold
$n^{p+1}\le\rho\le n^{p+2}$. Write $U_{n,k}$ for the upper integral recursion (2),
$U_{n,k,q}(x)=U_{n,k}(\max\{n^q,\min\{x,n^{q+1}\}\})$ for natural $q$, and $s=\rho/n^{p+1}$.
Then

$$U_{n,k+1}(\rho)=U_{n,k,p+1}(\rho)
  +\int_1^s U_{n,k,p+1}(\rho/r)\,dr+\int_s^n U_{n,k,p}(\rho/r)\,dr.$$

## Sources

- Heskes, Eisinga and Breitling (2014), Eq. (6), with $\Delta=1$: for $p<k$ the identity is their recursion for the piece $\tilde G_{k+1,k-p}$ on the half-open band $[n^{p+1},n^{p+2})$; the closed band and the bands with $p\ge k$ are derived here.
