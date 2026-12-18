# Test-function error from local ball averaging

Fix an integer $d\ge1$, a radius $R>0$, and a real, twice continuously differentiable, compactly supported function $f$ on $\mathbb R^d$. For a Borel measurable frequency field $w:[0,\infty)\times\mathbb R^d\to[0,1]$, an integer $n\ge1$, and a time $t\ge0$, set $v_n(t,x)=w(nt,n^{1/3}x)$ and $R_n=n^{-1/3}R$. Write $B(x,r)$ for the closed Euclidean ball of radius $r$ centered at $x$ and $|B(x,r)|$ for its Lebesgue volume. The rescaled local average is

$$
\bar v_n(t,x)=\frac{1}{|B(x,R_n)|}\int_{B(x,R_n)}v_n(t,y)\,dy.
$$

For fixed $n$ and $t$, changing $w(nt,\cdot)$ on a Lebesgue-null subset of $\mathbb R^d$ leaves this average unchanged. There is a finite constant $C=C(d,R,f)$, independent of $w$, $n$, and $t$, such that

$$
\left|\int_{\mathbb R^d} f(x)\bigl(\bar v_n(t,x)-v_n(t,x)\bigr)\,dx\right|\le Cn^{-2/3}.
$$

All spatial integrals use Lebesgue measure.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Biswas, A. M. Etheridge and A. Klimek, The spatial Lambda-Fleming-Viot process with fluctuating selection, Electron. J. Probab. 26 (2021), article 25, doi:10.1214/21-EJP593, Section 4.2, equation (4.2), p. 15, and Section 8.1, equations (8.7)–(8.8), pp. 27–28.
