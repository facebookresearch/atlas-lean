# A nonzero square-integrable solution near a chosen endpoint

Let $I=(a,b)$ be a nonempty open interval in $\mathbb R$, with either endpoint allowed to be infinite. Let $p,q,r$ be real measurable coefficients with $p,r>0$ almost everywhere and $p^{-1},q,r$ Lebesgue integrable on every compact subinterval of $I$. For a locally absolutely continuous function $f:I\to\mathbb C$ for which $pf'$ has a locally absolutely continuous representative, put $\tau f=r^{-1}(-(pf')'+qf)$, using that representative and taking derivatives almost everywhere. Here local absolute continuity means absolute continuity on every compact subinterval of $I$. For any two functions $f,g$ of this regularity, define the modified Wronskian at $x\in I$ by $W_x(f,g)=f(x)(pg')(x)-(pf')(x)g(x)$, with the values of $pf'$ and $pg'$ taken from their locally absolutely continuous representatives. Let $D_{\max}$ consist of the vectors of the complex Hilbert space $H=L^2(I,r\,dx)$ represented by such functions $f$ with $\tau f\in H$. For $f,g\in D_{\max}$, write $W_e(f,g)$ for the finite limit of $W_x(f,g)$ as $x$ tends from inside $I$ to $e\in\{a,b\}$. At each endpoint $e$ where $W_e$ is not identically zero on $D_{\max}\times D_{\max}$, choose $v_e\in D_{\max}$ with $W_e(\overline{v_e},v_e)=0$ and $W_e(v_e,g)\ne 0$ for some $g\in D_{\max}$. Define $Af=\tau f$ on the domain $D(A)$ of all $f\in D_{\max}$ satisfying $W_e(v_e,f)=0$ at each endpoint for which $v_e$ was chosen, with no condition at the other endpoints. Let $z\in\mathbb C$ be such that $A-zI_H:D(A)\to H$ is bijective with bounded inverse, where $I_H$ is the identity on $H$. For each $e\in\{a,b\}$ there exists a nonzero locally absolutely continuous function $u:I\to\mathbb C$ such that $pu'$ has a locally absolutely continuous representative and $\tau u=zu$ almost everywhere. For some $c\in I$, this same $u$ belongs to $L^2((a,c),r\,dx)$ if $e=a$, or to $L^2((c,b),r\,dx)$ if $e=b$; if $v_e$ was chosen, it also satisfies $\lim_{x\to e,\,x\in I}W_x(v_e,u)=0$, with the limit existing.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Initial data determine a Sturm–Liouville solution](sturm-liouville-initial-value-problem.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf, §9.2, Lemma 9.7, endpoint existence assertion and proof, pp. 224–225.
