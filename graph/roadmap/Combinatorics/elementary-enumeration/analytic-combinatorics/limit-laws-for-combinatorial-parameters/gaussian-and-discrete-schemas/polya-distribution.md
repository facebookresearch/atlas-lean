# Pólya's distribution

For $L>0$ the function

$$h_L(x)=\frac{1-\cos Lx}{\pi Lx^2}\qquad(x\ne0)$$

is a probability density on $\mathbb R$, and the distribution with this density has characteristic function $\omega_L(t)=(1-|t|/L)^+=\max(1-|t|/L,\,0)$. Write $H_L$ for its distribution function.

## Depends on

- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

- [A probability measure with integrable characteristic function has a bounded continuous density](integrable-characteristic-function-density.md)

## Proof outline

For $L=1$: the triangular density $(1-|x|)^+$ has the integrable characteristic function $2(1-\cos t)/t^2$, so the inversion theorem for integrable characteristic functions gives $\frac{1}{2\pi}\int 2(1-\cos s)s^{-2}e^{-isy}\,ds=(1-|y|)^+$; substituting $s=x$, $y=-t$ shows that $(1-\cos x)/(\pi x^2)$ is a probability density with characteristic function $(1-|t|)^+$. If $X$ has this law, then $X/L$ has density $h_L$ and characteristic function $(1-|t|/L)^+$.

## Sources

- Rick Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019; author's version 5 of 11 January 2019, §3.3.1, Example 3.3.15, p. 131, and Example 3.3.7, the triangular distribution, p. 127; the density $h_L$ and its characteristic function, with Theorem 3.3.1(e), in the proof of Theorem 3.4.17, p. 158.
  <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>
