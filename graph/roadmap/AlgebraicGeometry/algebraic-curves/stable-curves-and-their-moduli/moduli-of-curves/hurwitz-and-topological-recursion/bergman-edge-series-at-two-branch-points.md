# Bergman edge series at two branch points

**Definition (Eynard, §4.1.1, equations (4.3)–(4.5), pp. 553–554).** Let $(\Sigma,x,y,B)$ be a regular spectral curve, and let $a,b$ be simple branch points of $x$, not necessarily distinct. Choose local coordinates $s_a$ near $a$ and $s_b$ near $b$ with $s_a(z)^2=x(z)-x(a)$ for $z$ near $a$ and $s_b(w)^2=x(w)-x(b)$ for $w$ near $b$, as in (4.2). Use $s_a=s_b$ when $a=b$. When $a=b$, first subtract the diagonal term $ds_a(z)\,ds_a(w)/(s_a(z)-s_a(w))^2$ from $B(z,w)$; when $a\ne b$, use $B(z,w)$ unchanged. Write the Taylor expansion of the resulting bidifferential at $(a,b)$ as

$$\sum_{p,q\ge 0} B_{a,p;b,q}\,s_a(z)^p s_b(w)^q\,ds_a(z)\,ds_b(w).$$

The Bergman edge series is the formal series in $u^{-1}$ and $v^{-1}$

$$\check B_{a,b}(u,v)=\sum_{k,\ell\ge 0}\frac{(2k-1)!!(2\ell-1)!!}{2^{k+\ell+1}}\,B_{a,2k;b,2\ell}\,u^{-k}v^{-\ell},$$

with $(-1)!!=1$. Thus the series retains only the even Taylor indices in each coordinate, with the weights of (4.4). Remark 4.2 treats the Laplace encoding as formal rather than requiring convergence.

## Depends on

- [Eynard–Orantin spectral curve](eynard-orantin-spectral-curve.md)

## Sources

- B. Eynard, *Invariants of spectral curves and intersection theory of moduli spaces of complex curves*, Commun. Number Theory Phys. 8 (2014), §4.1, equation (4.2); §4.1.1, equations (4.3)–(4.5) and Remark 4.2, pp. 553–554, [doi:10.4310/CNTP.2014.v8.n3.a4](https://doi.org/10.4310/CNTP.2014.v8.n3.a4).
