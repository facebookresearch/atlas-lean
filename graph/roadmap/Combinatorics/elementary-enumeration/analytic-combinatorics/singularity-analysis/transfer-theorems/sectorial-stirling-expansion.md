# Stirling expansion in a complex sector

Let $0<\varepsilon<\pi$ and let $s$ tend to infinity with $|\arg s|\le\pi-\varepsilon$, where the argument is principal. Put $A(s)=\sqrt{2\pi}\exp((s+\tfrac12)\operatorname{Log}s-s)$, with the principal logarithm on the slit plane. There is a sequence of constants $(c_j)_{j\ge0}$, beginning with $c_0=1$, $c_1=1/12$, and $c_2=1/288$, such that for each integer $J\ge0$,

$$
\frac{\Gamma(s+1)}{A(s)}=\sum_{j=0}^{J}c_j s^{-j}+O(|s|^{-J-1}).
$$

The remainder is uniform in the stated closed sector for fixed $\varepsilon$ and $J$.



## Expansion

Use the Euler–Maclaurin route indicated in §B.3 and Note A.7. Apply the real summation formula separately to the real and imaginary parts of $t\mapsto\operatorname{Log}(s+t)$ on a finite interval in $t\ge0$, keeping the periodic Bernoulli kernel in the remainder. Choose an odd order $p\ge3$ so the bounded odd Bernoulli kernel applies. The uniform bound on the complex remainder follows by bounding the integrand with a constant times $|s+t|^{-p}$ and using $|s+t|\ge\sin(\varepsilon/2)(|s|+t)$ in the closed sector. Carry this estimate through the limit in the gamma product, fix the normalisation on the positive real ray, and exponentiate the log expansion with sufficiently many terms for the requested truncation. The real factorial equivalent by itself cannot supply the sector remainder.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Euler–Maclaurin formula](../../../../../Analysis/asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/euler-maclaurin-formula.md)
- [Periodic Bernoulli functions of odd degree are bounded](../../../../../Analysis/asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/bernoulli-kernel-norm-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§B.3, Stirling’s expansion and its complex sector of validity, p. 747](https://ac.cs.princeton.edu/home/AC.pdf); [Appendix A, Note A.7, Euler–Maclaurin summation with remainder, p. 726](https://ac.cs.princeton.edu/home/AC.pdf).
