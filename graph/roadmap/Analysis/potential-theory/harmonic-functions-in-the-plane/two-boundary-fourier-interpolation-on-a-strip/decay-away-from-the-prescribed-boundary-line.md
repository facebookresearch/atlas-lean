# Decay away from the prescribed boundary line

Fix $b>0$. On the closed height interval $0\le y\le b$, each of the two strip weights

$$L(k,y)=\frac{\sinh(k(b-y))}{\sinh(kb)},\qquad R(k,y)=\frac{\sinh(ky)}{\sinh(kb)},\qquad k=|\xi|>0,$$

is bounded uniformly over the strip heights and the nonzero frequencies. For every $0<\varepsilon<b$, the lower-data weight $L$ decreases rapidly as $k\to\infty$ uniformly for $\varepsilon\le y\le b$, and the upper-data weight $R$ decreases rapidly uniformly for $0\le y\le b-\varepsilon$. Here rapid decrease means that multiplication by any fixed power $k^m$, $m=0,1,\ldots$, still gives a quantity tending uniformly to zero. No decay is asserted on the line carrying the corresponding datum.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)

## Proof depends on

- [Two-trace Fourier formula for the strip](two-trace-fourier-formula-for-the-strip.md)
- [Decaying exponential tends to zero](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): writing the lower ratio in exponential form bounds it by $e^{-ky}$, since $1-e^{-2k(b-y)}\le 1-e^{-2kb}$. Reflection gives the corresponding bound $e^{-k(b-y)}$ for the upper weight.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): for $s>0$, $e^s\ge s^{m+1}/(m+1)!$. With $s=k\varepsilon$, this gives $k^m e^{-k\varepsilon}\to0$ independently of the height in each indicated range.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.5, p. 202, final observation following (5.3.31) and preceding Problem 5.3.1.
