# Perry’s free propagation estimate

For an integer $n\ge 1$, work in complex $L^2(\mathbb R^n)$ with Lebesgue measure and put $H_0=-\sum_{j=1}^n\partial_j^2$ on $H^2(\mathbb R^n)=W^{2,2}(\mathbb R^n)$, using weak derivatives of the real and imaginary parts. Let $D$ be the self-adjoint generator with the sign convention $e^{-isD}u(x)=e^{-ns/2}u(e^{-s}x)$ for $s\in\mathbb R$, and let $P_D$ be its spectral projection-valued measure. Fix $0<a<b<\infty$ and a smooth function $f:\mathbb R\to\mathbb C$ with compact support contained in $(a^2,b^2)$. Given $R\in\mathbb R$, set $J_+=(R,\infty)$ and $J_-=(-\infty,-R)$. For every positive integer $N$, there is a constant $C\ge 0$ such that, for either sign $\varepsilon\in\{+1,-1\}$ and every real $t$ with $\varepsilon t\ge 0$,

$$\big\|\mathbf{1}_{\{x:\,|x|<2a|t|\}}e^{-itH_0} f(H_0)P_D(J_\varepsilon)\big\|\le C(1+|t|)^{-N}.$$

Here $J_{+1}=J_+$ and $J_{-1}=J_-$, the indicator acts by multiplication, $|x|$ is Euclidean length, and the norm is the operator norm on $L^2(\mathbb R^n)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf, §12.2, equations (12.21)–(12.25) and Lemma 12.5, pp. 287–288.
