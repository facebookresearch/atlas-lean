# A probability measure with integrable characteristic function has a bounded continuous density

Let $\mu$ be a probability measure on $\mathbb R$ with characteristic function $\varphi(t)=\int e^{itx}\,\mu(dx)$. If $\int_{-\infty}^{\infty}|\varphi(t)|\,dt<\infty$, then $\mu$ has the bounded continuous density

$$f(y)=\frac{1}{2\pi}\int_{-\infty}^{\infty}e^{-ity}\varphi(t)\,dt.$$

## Depends on

- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

- [Inversion formula for characteristic functions](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)

## Proof outline

In the inversion formula the integrand is bounded by $(b-a)|\varphi(t)|$, so the limit is an absolutely convergent integral and $\mu$ has no atoms. Writing $(e^{-ita}-e^{-itb})/(it)$ as $\int_a^b e^{-ity}\,dy$ and applying Fubini's theorem gives $\mu((a,b))=\int_a^b f(y)\,dy$. The function $f$ is bounded by $\frac{1}{2\pi}\int|\varphi|$ and continuous by dominated convergence.

## Sources

- Rick Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019; author's version 5 of 11 January 2019, §3.3.1, Theorem 3.3.14 and its proof, p. 130.
  <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>
