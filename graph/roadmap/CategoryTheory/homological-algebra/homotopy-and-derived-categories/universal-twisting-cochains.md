# Universal twisting cochains of the bar and cobar constructions

Let $K$ be a field. For a coaugmented dg coalgebra $C$ and an augmented dg algebra $A$ over $K$, a *twisting cochain*, as on the page on twisting cochains, is a linear map $\tau\colon C\to A$ of degree $1$ with $\tau\circ\eta_C=0$, $\varepsilon_A\circ\tau=0$ and

$$
d_A\circ\tau+\tau\circ d_C+\tau\star\tau=0,
$$

where the convolution is $\tau\star\tau=\mu_A\circ(\tau\otimes\tau)\circ\Delta_C$ with $(\tau\otimes\tau)(x\otimes y)=(-1)^{|x|}\tau(x)\otimes\tau(y)$. Write $\mathrm{Tw}(C,A)$ for the set of twisting cochains $C\to A$.

1. For an augmented dg algebra $A$, the map $\pi_A\colon BA\to A$ from its bar construction with $\pi_A[a]=a$ for $a\in\bar A$, and $\pi_A=0$ on words of every other length, is a twisting cochain.
2. For a coaugmented dg coalgebra $C$, the map $\iota_C\colon C\to\Omega C$ to its cobar construction with $\iota_C(c)=s^{-1}(c-\varepsilon(c)1)$, a word of length one, is a twisting cochain.

## Expansion

A good expansion first checks the twisting equation and the two universal twisting cochains against Chapter 2 of Loday and Vallette, where the section and page are still to be identified, with its signs translated to the cohomological grading used here. It then has one page for $\pi_A$ and one for $\iota_C$.

## Depends on

- [Twisting cochains](../graded-convolution-and-augmented-twisting-cochai/twisting-cochain.md)
- [Graded convolution](../graded-convolution-and-augmented-twisting-cochai/conv.md)
- [Bar construction of an augmented dg algebra](bar-construction-of-a-dg-algebra.md)
- [Cobar construction of a coaugmented dg coalgebra](cobar-construction-of-a-dg-coalgebra.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (twisting morphisms and the universal twisting morphisms), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
