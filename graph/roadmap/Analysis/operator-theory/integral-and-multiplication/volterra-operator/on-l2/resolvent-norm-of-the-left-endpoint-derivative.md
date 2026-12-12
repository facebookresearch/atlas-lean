# Exact resolvent norm of the derivative with its left endpoint fixed

Let $Au=u'$ on complex $L^2(0,1)$ with domain $\{u\in H^1(0,1):u(0)=0\}$ and no right endpoint condition. For every $z\in\mathbb C$, $R(z)=(A-zI)^{-1}$ exists. Its operator norm is a strictly increasing function of $r=\Re z$ alone, given by

$$
\|R(z)\|=\begin{cases}
 \sin k/k,& r<1,\quad k\cot k=r,\quad 0<k<\pi,\\
 1,& r=1,\\
 \sinh h/h,& r>1,\quad h\coth h=r,\quad h>0.
\end{cases}
$$

The specified roots are unique. In particular the norm is $2/\pi$ on the imaginary axis and grows as $e^r/(2r)$ as $r\to+\infty$, although $A$ has empty spectrum. For any $M>0$, the set of $z$ with $\|R(z)\|>M$ is a right half-plane with vertical boundary.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the domain consists of functions with square-integrable weak first derivative whose absolutely continuous representative vanishes at zero.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the least stretch of $A-zI$ on unit domain vectors is the reciprocal of the norm of its inverse on $L^2$.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integrating factor gives $R(z)f(x)=\int_0^x e^{z(x-t)}f(t)\,dt$. It is bounded by Cauchy–Schwarz, has weak derivative $f+zR(z)f$, and gives the unique solution with zero left trace. The domain is dense since it contains smooth compactly supported functions, and the bounded inverse at zero gives closedness. Multiplication by $e^{i(\Im z)x}$ conjugates $R(r)$ to $R(z)$. It remains to minimize $\|u^\prime-ru\|_2^2/\|u\|_2^2$.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): choose $w(x)=\sin(kx)$ if $r<1$, $w(x)=x$ if $r=1$, and $w(x)=\sinh(hx)$ if $r>1$. The root equations ensure $w^\prime(1)=rw(1)$. In each case $w>0$ on $(0,1]$ and $-w^{\prime\prime}+r^2w=\lambda w$, with $\lambda=r^2+k^2$, $1$, or $r^2-h^2$ respectively. For $u$ in the domain, expanding the squared derivative of $u/w$ and integrating by parts yields $\|u^\prime-ru\|_2^2-\lambda\|u\|_2^2=\int_0^1 w^2|(u/w)^\prime|^2\,dx$. To justify the left endpoint, first integrate on $[\delta,1]$: the endpoint term there tends to zero since $w^\prime/w=O(1/\delta)$ at $\delta$ and $|u(\delta)|^2/\delta\le\int_0^\delta |u^\prime|^2\to0$. The right endpoint term vanishes by the Robin relation. Taking $u=w$ attains the lower bound, and substitution of the root equations into $1/\sqrt\lambda$ gives all three values.
- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md): at zero this agrees with the known integration norm. On $(0,\pi)$, $k\cot k$ decreases from $1$ to $-\infty$ since $k-\sin k\cos k$ is strictly positive there (differentiate from zero). On $(0,\infty)$, $h\coth h$ increases from $1$ to infinity since $\sinh h\cosh h-h>0$. The function $\sin k/k$ decreases from one to zero and $\sinh h/h$ increases from one to infinity, as follows by differentiating their numerators in the quotient rule. Hence the full norm profile is continuous and strictly increasing with range $(0,\infty)$. Finally $r-h=2h/(e^{2h}-1)\to0$, so $\sinh h/h\sim e^r/(2r)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), AMS Graduate Studies in Mathematics 157 (2014), §2.4, Problem 2.20, printed p. 88; resolvent convention (2.69)–(2.71), p. 83. Computing the inverse and showing that the spectrum is empty are posed as an exercise in Problem 2.20. The sharp three-regime norm profile, its level sets and its growth are deductions here.
