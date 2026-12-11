# Exit-age distribution of a steady flow

Sample an element of material in proportion to its contribution to the outlet flow. Its age is the elapsed time since it entered. Sampling by outlet flow is different from sampling material uniformly inside the vessel.

For a steady, conservative single-inlet, single-outlet flow with eventual exit, let $L$ be the finite nonzero outlet-flow measure on material elements $\Omega$, and let $P=L/L(\Omega)$ be the sampling probability on those elements. Let $T:\Omega\to\mathbb R$ be the travel time, almost everywhere measurable and nonnegative almost everywhere under $L$. The exit-age law is the probability measure $\mu=T_*P$ on times; it gives no mass to negative times, and its cumulative distribution is $F(t)=\mu((-\infty,t])=P(\{\omega:T(\omega)\le t\})$. If $\mu$ has density $E$ with respect to Lebesgue measure restricted to $[0,\infty)$, with $E$ integrable and nonnegative almost everywhere there, then $F(t)=\int_{[0,t]} E(s)\,ds$ for $t\ge0$ and $\int_0^\infty E(s)\,ds=1$. If $T=\tau$ $P$-almost everywhere for some $\tau\ge0$, then $\mu=\delta_\tau$ has no ordinary Lebesgue density; $F$ is zero before $\tau$ and one at and after $\tau$, with a unit jump there.

In a conservative ideal pulse test with a representative inlet tracer, constant outlet volumetric flow, and complete recovery, the normalized outlet concentration is $E(t)=c_{\rm out}(t)/\int_0^\infty c_{\rm out}(s)\,ds$ when the response is a density and the integral is finite and positive. Normalization is by tracer amount passing the outlet, not by the peak concentration.

## Expansion

Statement prerequisites:

- [An atom is a jump of the cumulative distribution function](../../../Probability/distributions/distribution-functions/cumulative-distribution-function/measure-singleton-eq-cdf-sub-left-lim.md), for the distinction between continuous exit curves and a fixed transit time.

Proof prerequisites:

None; the pulse formula normalizes the outlet tracer flux, whose constant flow factor cancels.

## Sources

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 16, Residence Time Distributions of Chemical Reactors](https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf), §16.2.1 (pulse response) and §16.4.1 (ideal plug flow).
