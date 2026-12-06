# Generating function of $m$-regular linear stacks

**Setting.** A *stack* on $[n]=\{1,\dots,n\}$ is a noncrossing diagram (arcs drawn above the line, no loops or multiple arcs). A stack is **$m$-regular** if every arc $(i,j)$ has length $j-i\ge m$ and **linear** if every vertex has degree at most $2$. A **zigzag stack** is a noncrossing diagram of maximum degree $2$ in which the two arcs at any degree-$2$ vertex lie on the same side of it.

Let $r_m(n)$ count $m$-regular linear stacks on $[n]$, $R_m(x)=\sum_{n\ge0}r_m(n)x^n$ with $r_m(0)=1$, and let $Z(x)=\sum_n z(n)x^n$ count zigzag stacks, with $z(0)=1$. Decimal constants below are rounded to the places shown.

**Theorem.**

*(1)* *(Zigzag stacks.)* $x^2(x-1)Z^3(x)+2xZ^2(x)-(x+1)Z(x)+1=0$, and $z(n)\sim\gamma\,\omega^n\,n^{-3/2}$ for some constant $\gamma$, where $\omega=4.6107186$.

*(2)* *(Reduction.)* For a vertex $v$ of a diagram, let $\mathrm{ldeg}(v)$ be the number of arcs $(u,v)$ with $u<v$ and $\mathrm{rdeg}(v)$ the number of arcs $(v,w)$ with $w>v$. An **$m$-reduced zigzag stack** on $[n]$ is a zigzag stack such that (a) $\mathrm{ldeg}(i)+\mathrm{rdeg}(i+m-1)\le2$ for $1\le i\le n-m+1$, and (b) for $1\le i<j\le n$, if $\mathrm{ldeg}(i)>0$ and $\mathrm{rdeg}(j)>0$ then $j-i\ge m-1$. Let $z_m(n)$ count them, with $z_m(0)=1$, and $Z_m(x)=\sum_{n\ge0}z_m(n)x^n$. For $m\ge2$, the reduction $\theta_m$, which replaces every arc $(i,j)$ of an $m$-regular linear stack on $[n+m-1]$ by $(i,j-m+1)$ and then deletes the vertices $n+1,\dots,n+m-1$, is a bijection onto the $m$-reduced zigzag stacks on $[n]$. Hence $z_m(n)=r_m(n+m-1)$, i.e. $R_m(x)=1+x+\dots+x^{m-2}+x^{m-1}Z_m(x)$.

*(3)* *(Main equation.)* For every $m\ge2$, $R_m$ satisfies the quintic

$$\sum_{j=0}^{5}c_j(x)R_m^j=0,$$

with $c_0=(x-1)(x^m-1)^3$, $c_1=(x^m-1)^2(x^{2m+1}-2x^{m+2}-x^{m+1}+x^m-3x^3+8x^2-3x-1)$, $c_2=-x(x-1)(x^m-1)(5x^{2m+1}-6x^{m+2}-9x^{m+1}+5x^m-3x^3+12x^2+x-5)$, $c_3=x^2(x-1)^2(x^m-1)(11x^{m+1}-8x^2-11x+8)$, $c_4=x^3(x-1)^3(-11x^{m+1}+4x^2+11x-4)$, $c_5=4x^5(x-1)^4$.

*(4)* *(Asymptotics.)* For fixed $m\ge2$, $r_m(n)\sim\gamma_m\,\omega_m^n\,n^{-3/2}$; for $m=2$ this recovers $r_2(n)\sim0.250536155\times4.1012475^n\,n^{-3/2}$, and e.g. $r_3(n)\sim0.19005341\times3.5271506^n\,n^{-3/2}$.

## Remarks

Stacks and queues are the building blocks into which protein contact maps decompose. RNA secondary structures are $2$-regular stacks of maximum degree $1$; *extended* RNA secondary structures, in which a base may pair twice, are exactly the $2$-regular linear stacks, so $r_2(n)$ counts them.

## Expansion

The Chen–Deng–Du reduction shortens every arc by $m-1$ in a way that is bijective onto $m$-reduced zigzag stacks, explaining the shift $z_m(n)=r_m(n+m-1)$. Zigzag stacks are enumerated by the primary component decomposition: the connected component containing vertex $1$ splits $[n]$ into intervals carrying smaller structures, which turns into an algebraic equation for the generating function; the $m$-reduced condition forbids certain substructures, adding the $x^m$ terms. Algebraicity of $R_m$ gives a linear recurrence with polynomial coefficients, and the square-root singularity found by Newton–Puiseux expansion gives the universal $n^{-3/2}$ factor.

## Sources

- William Y. C. Chen, Qiang-Hui Guo, Lisa H. Sun and Jian Wang, "Zigzag Stacks and m-Regular Linear Stacks", Journal of Computational Biology 21(12) (2014) 915–935, <https://doi.org/10.1089/cmb.2014.0133>; arXiv:1406.0947 (2014), whose numbering is used here: Theorems 1.5, 2.1 and 2.2, the definition of $m$-reduced zigzag stacks and the relation (1.5) in Section 1, Section 3 (the reduction $\theta_m$ and Theorem 3.1), and Section 4, <https://doi.org/10.48550/arXiv.1406.0947>.
