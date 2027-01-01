# Inner-arc bound for Delta transfer

Fix $0<\theta<\pi/2$ and real exponents $a,b$. For integers $n\ge2$, let $C_n$ be the arc $w=1+n^{-1}e^{it}$ with $\theta\le t\le 2\pi-\theta$, and put

$$
W(w)=\Bigl|(1-w)^{-a}\Bigl(\operatorname{Log}\frac{1}{1-w}\Bigr)^b\Bigr| ,
$$

where $\operatorname{Log}$ is the principal logarithm and the powers are principal powers.

There is a constant $A$ depending only on $a,b,\theta$ such that, for all sufficiently large $n$,

$$
\int_{C_n} W(w)|w|^{-n-1}\,|dw|\le A n^{a-1}(\log n)^b ,
$$

the integral being taken with respect to arc length.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Principal value of a complex power](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [ML estimate for contour integrals](../../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

The arc has length at most $2\pi/n$, and $|w|\ge1-1/n$ on it, so $|w|^{-n-1}=O(1)$ there. On $C_n$ one has $|1-w|=1/n$, so $|(1-w)^{-a}|=n^a$, and $\sup_{C_n}\bigl|\operatorname{Log}\frac1{1-w}\bigr|^b\sim(\log n)^b$ because the logarithm varies little along the arc (step 1 of Flajolet and Odlyzko's proof of their Theorem 2, (3.3)).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, proof of Theorem VI.3(i), part (1) (the inner circle, "From trivial bounds"), printed p. 391](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Andrew Odlyzko, "Singularity analysis of generating functions", *SIAM Journal on Discrete Mathematics* 3(2):216–240, 1990, doi:10.1137/0403019, [Theorem 2 and step 1 of its proof (logarithms with their principal determination; the smaller circle, (3.3)), pp. 225–226](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf); read in the scan of the published article on the first author's publications page.
