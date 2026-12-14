# Side-segment bound for Delta transfer

Fix $0<\theta<\pi/2$, $0<\delta<1/2$ and real exponents $a,b$. For integers $n$ with $1/n<\delta$, let $S_{n,+}$ and $S_{n,-}$ be the two segments $w=1+re^{\pm i\theta}$ with $1/n\le r\le\delta$, and put

$$
W(w)=|1-w|^{-a}\bigl(\log(1/|1-w|)\bigr)^b .
$$

There is a constant $A$ depending only on $a,b,\theta,\delta$ such that, for all sufficiently large $n$,

$$
\int_{S_{n,+}} W(w)|w|^{-n-1}\,|dw|\le A n^{a-1}(\log n)^b
\qquad\text{and}\qquad
\int_{S_{n,-}} W(w)|w|^{-n-1}\,|dw|\le A n^{a-1}(\log n)^b ,
$$

the integrals being taken with respect to arc length.

## Depends on

None.

## Proof depends on

- [Integrability of $e^{-t} t^n$ on $(0, \infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md)

## Expansion

- The source proves the case $b=0$. On $S_{n,+}$, with $w=1+e^{i\theta}t/n$ and $|w|\ge1+(t/n)\cos\theta$, the side integral is at most $n^{a-1}J_n$ with $J_n=\int_1^\infty t^{-a}(1+t\cos\theta/n)^{-n-1}\,dt$, and the $J_n$ are bounded because they converge to $\int_1^\infty t^{-a}e^{-t\cos\theta}\,dt$, which is finite since $\cos\theta>0$.
- For $b\ne0$, Flajolet and Odlyzko's proof of their Theorem 2 splits the side at distance $(\log n)^2/n$ from $1$, and bounds majorants of the form $|(1-w)^{-a}L(1/(1-w))|$ with $L(u)=(\log u)^b$, the logarithm taken with its principal determination at the complex number $1/(1-w)$. The majorant $W$ above uses the logarithm of the modulus $1/|1-w|$ instead. A good expansion states the side bound for $W$ itself, with a source that settles it.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, proof of Theorem VI.3(i), part (2) (the rectilinear parts), printed p. 391, and the remark that similar bounding techniques cover logarithmic factors, printed p. 392](https://ac.cs.princeton.edu/home/AC.pdf).
- [Authors' errata, printed p. 391](https://ac.cs.princeton.edu/errata): the first integral in (2) needs a factor $1/n$ from the change of variable, and the exponent in the definition of $J_n$ is $-n-1$.
- Philippe Flajolet and Andrew Odlyzko, "Singularity analysis of generating functions", *SIAM Journal on Discrete Mathematics* 3(2):216–240, 1990, doi:10.1137/0403019, [Theorem 2 and step 2 of its proof (the rectilinear contour, (3.4)–(3.8)), pp. 226–227, with the splitting of the proof of Corollary 1, (2.19)–(2.23), pp. 223–224](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf); read in the scan of the published article on the first author's publications page.
