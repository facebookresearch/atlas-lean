# Stirling expansion in a complex sector

Let $0<\varepsilon<\pi$ and let $s$ tend to infinity with $|\arg s|\le\pi-\varepsilon$, where the argument is principal. Put $A(s)=\sqrt{2\pi}\exp((s+\tfrac12)\operatorname{Log}s-s)$, with the principal logarithm on the slit plane. There is a sequence of constants $(c_j)_{j\ge0}$, beginning with $c_0=1$, $c_1=1/12$, and $c_2=1/288$, such that for each integer $J\ge0$,

$$\frac{\Gamma(s+1)}{A(s)}=\sum_{j=0}^{J}c_j s^{-j}+O(|s|^{-J-1}).$$

The remainder is uniform in the stated closed sector for fixed $\varepsilon$ and $J$.

Since $\Gamma(s+1)=s\Gamma(s)$ and $A(s)=\sqrt{2\pi}\,s^{s+1/2}e^{-s}$, the quotient is the scaled gamma function $\Gamma^{*}$ of the source below, and the $c_j$ are its coefficients $g_j$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Asymptotic expansion of the logarithm of the gamma function in a sector](log-gamma-expansion-in-a-sector.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15, [§5.11(i)](https://dlmf.nist.gov/5.11), equations (5.11.3) and (5.11.4): $\Gamma(z)=e^{-z}z^{z}(2\pi/z)^{1/2}\Gamma^{*}(z)\sim e^{-z}z^{z}(2\pi/z)^{1/2}\sum_{k\ge0}g_k z^{-k}$ as $z\to\infty$ in $|\operatorname{ph}z|\le\pi-\delta$, with $g_0=1$, $g_1=\tfrac1{12}$, $g_2=\tfrac1{288}$, $g_3=-\tfrac{139}{51840}$.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, which gives the same first coefficients $1,\tfrac1{12},\tfrac1{288},-\tfrac{139}{51840}$ and states the validity "for all $s\to\infty$ in $|\arg(s)|<\pi-\delta$ (any $\delta>0$)": [§B.3, p. 747](https://ac.cs.princeton.edu/home/AC.pdf).
