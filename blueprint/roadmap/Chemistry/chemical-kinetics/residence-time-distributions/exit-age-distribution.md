# Exit-age distribution of a steady flow

Sample an element of material in proportion to its contribution to the outlet flow. Its age is the elapsed time since it entered. Sampling by outlet flow is different from sampling material uniformly inside the vessel.

For a steady single-inlet, single-outlet flow, suppose that the material being tracked is conserved and eventually exits. Let $T$ be the nonnegative travel time of an outlet-flow-weighted element. Its exit-age distribution is the probability law $P$ of $T$, with cumulative distribution $F(t)=P(T\le t)$. When a density exists, $F(t)=\int_0^t E(s)\,ds$ for $t\ge0$ and $\int_0^\infty E(s)\,ds=1$. A fixed transit time instead gives a point mass, not an ordinary density.

In a conservative ideal pulse test with a representative inlet tracer, constant outlet volumetric flow, and complete recovery, the normalized outlet concentration is $E(t)=c_{\rm out}(t)/\int_0^\infty c_{\rm out}(s)\,ds$ when the response is a density and the integral is finite and positive. Normalization is by tracer amount passing the outlet, not by the peak concentration.

## Expansion

Statement prerequisites:

- [An atom is a jump of the cumulative distribution function](../../../Probability/distributions/distribution-functions/cumulative-distribution-function/measure-singleton-eq-cdf-sub-left-lim.md), for the distinction between continuous exit curves and a fixed transit time.

Proof prerequisites:

None; the pulse formula normalizes the outlet tracer flux, whose constant flow factor cancels.

## Sources

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 16, Residence Time Distributions of Chemical Reactors](https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf), §16.2.1 (pulse response) and §16.4.1 (ideal plug flow).
