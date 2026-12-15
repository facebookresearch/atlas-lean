# Side-segment bound for Delta transfer

Fix $0<\theta<\pi/2$, $0<\delta<1/2$ and real exponents $a,b$. For integers $n$ with $1/n<\delta$, let $S_{n,+}$ and $S_{n,-}$ be the two segments $w=1+re^{\pm i\theta}$ with $1/n\le r\le\delta$, and put

$$
W(w)=\Bigl|(1-w)^{-a}\Bigl(\operatorname{Log}\frac{1}{1-w}\Bigr)^b\Bigr| ,
$$

where $\operatorname{Log}$ is the principal logarithm and the powers are principal powers.

There is a constant $A$ depending only on $a,b,\theta,\delta$ such that, for all sufficiently large $n$,

$$
\int_{S_{n,+}} W(w)|w|^{-n-1}\,|dw|\le A n^{a-1}(\log n)^b
\qquad\text{and}\qquad
\int_{S_{n,-}} W(w)|w|^{-n-1}\,|dw|\le A n^{a-1}(\log n)^b ,
$$

the integrals being taken with respect to arc length.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Principal value of a complex power](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Proof outline

On $S_{n,+}$ put $w=1+e^{i\theta}t/n$ with $1\le t\le n\delta$; then $|w|\ge1+(t/n)\cos\theta$, and the factor $1/n$ from the change of variable gives $n^{a-1}$ in front of an integral in $t$. For $b=0$ that integral is at most $J_n=\int_1^\infty t^{-a}(1+t\cos\theta/n)^{-n-1}\,dt$, and the $J_n$ are bounded because they converge to $\int_1^\infty t^{-a}e^{-t\cos\theta}\,dt$, which is finite since $\cos\theta>0$ (part (2) of the source's proof of Theorem VI.3(i), with the errata). For general $b$, Flajolet and Odlyzko split the side at $t=(\log n)^2$. On $1\le t\le(\log n)^2$ the supremum of $\bigl|\operatorname{Log}\frac1{1-w}\bigr|^b$ is asymptotic to $(\log n)^b$ by slow variation, and the remaining integral is bounded as for $b=0$ ((3.4)–(3.5)). On $t\ge(\log n)^2$, $\bigl|\operatorname{Log}\frac1{1-w}\bigr|^b$ is at most a linear function of $1/|1-w|$, hence $O(n)$, while the kernel is already exponentially small, so this part is $O(n^{a-2})$ ((3.6)–(3.8), using the bound (2.22)–(2.23)). The segment $S_{n,-}$ is symmetric.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, proof of Theorem VI.3(i), part (2) (the rectilinear parts), printed p. 391, and the remark that similar bounding techniques cover logarithmic factors, printed p. 392](https://ac.cs.princeton.edu/home/AC.pdf).
- [Authors' errata, printed p. 391](https://ac.cs.princeton.edu/errata): the first integral in (2) needs a factor $1/n$ from the change of variable, and the exponent in the definition of $J_n$ is $-n-1$.
- Philippe Flajolet and Andrew Odlyzko, "Singularity analysis of generating functions", *SIAM Journal on Discrete Mathematics* 3(2):216–240, 1990, doi:10.1137/0403019, [Theorem 2 and step 2 of its proof (logarithms with their principal determination, p. 226; the rectilinear contour, (3.4)–(3.8)), pp. 225–226, with the splitting of the proof of Corollary 1, (2.19)–(2.23), pp. 223–224](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf); read in the scan of the published article on the first author's publications page.
