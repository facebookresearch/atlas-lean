# Linear ODEs with measurable bounded coefficients

Let $T>0$, $A\in L^\infty(0,T;M_m(\mathbb R))$, $f\in L^2(0,T;\mathbb R^m)$, and $c_0\in\mathbb R^m$. There is a unique absolutely continuous $c:[0,T]\to\mathbb R^m$ with $c'\in L^2(0,T;\mathbb R^m)$ such that $c'+A(t)c=f$ almost everywhere and $c(0)=c_0$.

## Proof sketch

On $C([0,T];\mathbb R^m)$ write $c=g+Lc$, where $g(t)=c_0+\int_0^t f(s)\,ds$ and $(Lc)(t)=-\int_0^t A(s)c(s)\,ds$. Iterating the integral over the ordered time simplex gives $\|L^k\|\le (T\|A\|_\infty)^k/k!$. Thus $\sum_{k\ge0}L^kg$ converges uniformly to a solution. The integral equation gives absolute continuity; boundedness of $c$ on $[0,T]$ gives $c'=f-Ac\in L^2$. A difference of two solutions satisfies $d=L^kd$ for all $k$, so the factorial bound gives $d=0$.

## Depends on

## Sources

- Eduardo D. Sontag, [Mathematical Control Theory: Deterministic Finite Dimensional Systems](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Appendix C.4, equations (C.23)–(C.26), printed pp. 487–488. Apply the bounded measurable coefficient and locally integrable forcing result with coefficient $-A$ and forcing $f$; the latter is integrable on the finite interval. The extra $L^2$ derivative assertion follows from $c'=f-Ac$ as above.
