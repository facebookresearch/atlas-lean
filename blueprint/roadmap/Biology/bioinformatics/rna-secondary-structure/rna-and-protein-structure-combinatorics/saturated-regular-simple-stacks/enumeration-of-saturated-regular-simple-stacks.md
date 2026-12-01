# Enumeration of saturated regular simple stacks

**Definitions.** A diagram on $[n]$ is a set of arcs $(i,j)$, $i<j$. A *stack* is a noncrossing diagram (no $i<k<j<l$ with arcs $(i,j),(k,l)$). It is *$m$-regular* if every arc has length $j-i\ge m$, and *simple* if every vertex has degree at most $1$; an RNA secondary structure is a 2-regular simple stack. An *extended* $m$-regular simple stack allows the two terminal vertices $1$ and $n$ degree up to $2$. A structure is *saturated* if no arc can be added without violating the length, degree or noncrossing constraints (local minima of the Nussinov–Jacobson energy, which counts $-1$ per arc). A structure is *$k$-saturated* if it is saturated and has exactly $k$ fewer arcs than an optimal (maximum-arc) structure.

**Theorem (saturated $m$-regular simple stacks).** The number $R_s(n,k;m)$ of saturated $m$-regular simple stacks on $[n]$ with $k$ arcs is

$$R_s(n,k;m)=[x^{n-2k}y^k]\,\frac{\bigl(y-y^2+xy+x^{m-1}(1-y)^2-x^{m+1}\bigr)^{k+1}}{(k+1)(1-x)^{k+1}(1-y)^{2(k+1)}}\qquad(n\ge m-1,\ k\ge0).$$

For $0\le n\le m-2$ the empty stack is the only one, so $R_s(n,0;m)=1$ and $R_s(n,k;m)=0$ for $k\ge1$, while the formula gives $0$ for every $k$ (the source prints the range $n,k\ge0$). For $m=2$ and $n\ge1$,

$$R_s(n,k;2)=\frac{1}{k+1}\sum_{t=1}^{k+1}\binom{k+1}{t}\binom{2t+k-1}{t-1}\binom{t}{n-2k-t}.$$

Since the number of $k$-saturated 2-regular simple stacks is $LO_k(n)=R_s(n,\lfloor\frac{n-1}2\rfloor-k;2)$, this recovers Clote's count of optimal structures ($LO_0(0)=1$, $LO_0(n)=1$ for odd $n$, and $LO_0(n)=n(n+2)/8$ for even $n\ge2$) and gives closed forms such as $LO_1(n)=\frac{(n-1)(n-3)}{192}(n^2+8n+31)$ for odd $n\ge3$ and $LO_1(n)=\frac{(n-2)(n-4)}{9216}(n^4+12n^3+68n^2-288n-2304)$ for even $n\ge2$, while $LO_1(0)=LO_1(1)=\dots=LO_1(4)=0$. At $n=0$ the even closed forms would give $LO_0(0)=0$ and $LO_1(0)=-2$, so they are stated only for even $n\ge2$, as in the source ((1.1) holds for $n\ge1$ with $LO_0(0)=1$, and Corollary 2 is stated for $n\ge3$).

**Theorem (extended stacks).** The number $ELO(n,k)$ of saturated extended 2-regular simple stacks with $n\ge6$ vertices and $k\ge3$ arcs is

$$ELO(n,k)=\sum_{t=1}^{k+1}\sum_{i=1}^{4}\binom{k+1}{t}\binom{2t+k}{t-1}\binom{t}{n-2k-2-t+i}P_i(k,t),$$

where $(x)_r=x(x-1)\cdots(x-r+1)$ is the $r$-th falling factorial and the four rational functions $P_1,P_2,P_3,P_4$ are

$$\begin{aligned}
P_1(k,t) &= \frac{2(k-t+1)}{(k+1)_3(k+2t)_2}\bigl(k^3+(4t-2)k^2+(2t^2-4t+1)k-2t^3-4t^2+4t\bigr),\\
P_2(k,t) &= \frac{k-t+1}{(k+1)_4(k+2t)_2}\bigl(7k^4+(22t-22)k^3+(-3t^2-49t+17)k^2-(22t^3+13t^2-37t+2)k+6t^4+44t^3-4t^2-18t\bigr),\\
P_3(k,t) &= \frac{2(k-t+1)_2}{(k+1)_4(k+2t)_3}\bigl(k^4+(7t-6)k^3+(15t^2-32t+13)k^2+(7t^3-44t^2+45t-12)k-4t^4-18t^3+48t^2-30t+4\bigr),\\
P_4(k,t) &= \frac{(t-1)(k+t+1)}{(k+1)_4(k+2t)_5}\bigl(4k^6+(16t-42)k^5+(8t^2-106t+160)k^4-(24t^3-26t^2-204t+270)k^3\\
&\quad +(-10t^4+132t^3-244t^2-50t+196)k^2+(13t^5-8t^4-217t^3+468t^2-208t-48)k-2t^6-20t^5+66t^4+68t^3-304t^2+192t\bigr).
\end{aligned}$$

It is obtained by summing a uniform formula over the six types of primary component (the connected components containing vertices $1$ and $n$), and it specializes to the known count of optimal extended 2-regular simple stacks.

## Expansion

The Schmitt–Waterman bijection maps secondary structures to linear trees, and a Schröder-tree-type bijection maps unlabelled linear trees to forests of small trees, each with labelled ($(n-k+1)!$ to one) and asterisked leaves. Saturation translates into two local restrictions on the trees: the fiber of each outermost internal vertex has $m-1$ or $m$ leaves, and every other fiber has at most $m$ consecutive leaves. The forests satisfying these restrictions factor as $(k+1)$-th powers of a bivariate series, and Lagrange-type extraction gives the coefficient formula. Extended stacks are handled by first fixing the primary component and its four kinds of attached substructures, then counting the remaining forests.

## Sources

- Q. Guo, Y. Jin, L. H. Sun, M. Weng, "A semi-bijective algorithm for saturated extended 2-regular simple stacks", arXiv:2112.13087 (2021), Section 1 (definitions, Clote's and Guo et al.'s formulas), Theorem 1, Theorem 2, Corollaries 1–2, Theorem 3, <https://doi.org/10.48550/arXiv.2112.13087>.
