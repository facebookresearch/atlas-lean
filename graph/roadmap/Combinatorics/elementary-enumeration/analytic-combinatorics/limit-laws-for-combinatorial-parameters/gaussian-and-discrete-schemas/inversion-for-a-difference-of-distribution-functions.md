# Fourier inversion for a difference of distribution functions

Let $K_1$ and $K_2$ be distribution functions on $\mathbb R$ of laws with mean $0$, whose characteristic functions $\kappa_1,\kappa_2$ are integrable over $\mathbb R$. Then for every real $x$,

$$K_1(x)-K_2(x)=\frac{1}{2\pi}\int_{-\infty}^{\infty}-e^{-itx}\,\frac{\kappa_1(t)-\kappa_2(t)}{it}\,dt.$$

## Depends on

- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

- [A probability measure with integrable characteristic function has a bounded continuous density](integrable-characteristic-function-density.md)
- [First-order Taylor bound for the characteristic function](../../../../../Probability/characteristic-functions/taylor-bounds-for-characteristic-functions/norm-char-fun-sub-one-le.md)
- [Riemann–Lebesgue lemma on $\mathbb R^n$](../../../../../Analysis/function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md)

## Proof outline

Each law has the bounded continuous density $k_i(y)=\frac{1}{2\pi}\int e^{-ity}\kappa_i(t)\,dt$. Integrating the difference of the densities from $a$ to $x$ and applying Fubini's theorem gives $\Delta K(x)-\Delta K(a)=\frac{1}{2\pi}\int(e^{-ita}-e^{-itx})\frac{\kappa_1(t)-\kappa_2(t)}{it}\,dt$ with $\Delta K=K_1-K_2$. Because the laws have mean $0$, $(\kappa_1(t)-\kappa_2(t))/(it)$ is bounded near $0$, and it is integrable. Letting $a\to-\infty$ and applying the Riemann–Lebesgue lemma gives the formula.

## Sources

- Rick Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019; author's version 5 of 11 January 2019, §3.4.4, Lemma 3.4.19 and its proof, pp. 158–159.
  <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>
