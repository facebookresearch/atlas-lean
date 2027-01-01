# Local contour bounds for Delta transfer

Fix $0<\theta<\pi/2$, $0<\delta<1/2$ and real exponents $a,b$. For integers $n$ with $1/n<\delta$, let $C_n$ be the arc $w=1+n^{-1}e^{it}$ with $\theta\le t\le 2\pi-\theta$. Let $S_{n,+}$ and $S_{n,-}$ be the two segments $w=1+re^{\pm i\theta}$ with $1/n\le r\le\delta$. Put

$$
W(w)=\Bigl|(1-w)^{-a}\Bigl(\operatorname{Log}\frac{1}{1-w}\Bigr)^b\Bigr| ,
$$

where $\operatorname{Log}$ is the principal logarithm and the powers are principal powers.

There is a constant $A$ depending only on $a,b,\theta,\delta$ such that, for all sufficiently large $n$,

$$
\int_{C_n\cup S_{n,+}\cup S_{n,-}} W(w)|w|^{-n-1}\,|dw|
\le A n^{a-1}(\log n)^b .
$$

The integral sums the three integrals with respect to arc length.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Principal value of a complex power](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [Inner-arc bound for Delta transfer](inner-arc-bound-for-delta-transfer.md)
- [Side-segment bound for Delta transfer](side-segment-bound-for-delta-transfer.md)

## Proof outline

The integral over $C_n\cup S_{n,+}\cup S_{n,-}$ is the sum of the integral over the arc $C_n$ and the integrals over the two segments, and each of the three is at most a constant multiple of $n^{a-1}(\log n)^b$ by the [inner-arc bound](inner-arc-bound-for-delta-transfer.md) and the [side-segment bound](side-segment-bound-for-delta-transfer.md). Hence if $K\ge0$ and $|F(w)|\le K W(w)$ on these pieces, the same bound for the absolute integral with $|F(w)|$ in place of $W(w)$ carries the explicit factor $K$; shortening the segments cannot increase the positive integral.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, proof of Theorem VI.3(i), parts (1)–(2) and the summary that each part of the split contour contributes $O(n^{\alpha-1})$, with the extension to logarithmic factors, printed pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf); [authors' errata, p. 391 entries for the rescaled side integral](https://ac.cs.princeton.edu/errata).
- Philippe Flajolet and Andrew Odlyzko, "Singularity analysis of generating functions", *SIAM Journal on Discrete Mathematics* 3(2):216–240, 1990, doi:10.1137/0403019, [Theorem 2 and its proof, with logarithms taken with their principal determination, (3.3)–(3.10), pp. 225–227](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf); read in the scan of the published article on the first author's publications page.
