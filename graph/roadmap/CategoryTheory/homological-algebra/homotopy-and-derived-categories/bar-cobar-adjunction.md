# Bar–cobar adjunction through twisting cochains

Let $K$ be a field, $A$ an augmented dg algebra and $C$ a conilpotent coaugmented dg coalgebra over $K$. Let $\mathrm{Tw}(C,A)$ be the set of twisting cochains $C\to A$, and let $\pi_A\colon BA\to A$ and $\iota_C\colon C\to\Omega C$ be the universal twisting cochains of the bar and cobar constructions. The maps

$$
\operatorname{Hom}_{\mathrm{dga}}(\Omega C,A)\xrightarrow{\;f\,\mapsto\, f\circ\iota_C\;}\mathrm{Tw}(C,A)\xleftarrow{\;g\,\mapsto\,\pi_A\circ g\;}\operatorname{Hom}_{\mathrm{dgc}}(C,BA)
$$

are bijections, where $\operatorname{Hom}_{\mathrm{dga}}$ consists of the morphisms of augmented dg algebras and $\operatorname{Hom}_{\mathrm{dgc}}$ of the morphisms of coaugmented dg coalgebras. For $\tau\in\mathrm{Tw}(C,A)$ the inverse images are the algebra map $f_\tau$ with $f_\tau(s^{-1}c_1\otimes\cdots\otimes s^{-1}c_n)=\tau(c_1)\cdots\tau(c_n)$ for $c_i\in\bar C$ (the empty product being $1$), and

$$
g_\tau(x)=\varepsilon(x)\,1+\sum_{n\ge 1}(s\tau)^{\otimes n}\bigl(\bar\Delta^{(n)}(x-\varepsilon(x)1)\bigr),
$$

where $s\tau\colon\bar C\to s\bar A$ sends $c$ to $s(\tau(c))$; the sum is finite because $C$ is conilpotent. Both bijections are natural in $A$ for morphisms $\phi$ of augmented dg algebras and in $C$ for morphisms $\psi$ of coaugmented dg coalgebras between conilpotent ones, which act on twisting cochains by $\tau\mapsto\phi\circ\tau\circ\psi$. So $\Omega$, restricted to conilpotent coaugmented dg coalgebras, is left adjoint to $B$, with unit $\upsilon_C=g_{\iota_C}\colon C\to B\Omega C$ and counit $\epsilon_A=f_{\pi_A}\colon\Omega BA\to A$.

## Expansion

A good expansion first checks the two bijections and the formulas for $f_\tau$ and $g_\tau$ against Chapter 2 of Loday and Vallette, where the section and page are still to be identified, with its signs translated to the cohomological grading used here. It then has a page for the bijection with algebra maps out of $\Omega C$, one for the bijection with coalgebra maps into $BA$, where conilpotence is used, and one for naturality, the unit and the counit.

## Depends on

- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)
- [Bar construction of an augmented dg algebra](bar-construction-of-a-dg-algebra.md)
- [Cobar construction of a coaugmented dg coalgebra](cobar-construction-of-a-dg-coalgebra.md)
- [Universal twisting cochains of the bar and cobar constructions](universal-twisting-cochains.md)
- [Maps of Hom complexes](../complexes-and-homology/hom-complexes-and-coefficients/maps-of-hom-complexes/map.md)

## Proof depends on

- [Cofreeness of the tensor coalgebra among conilpotent coalgebras](tensor-coalgebra-cofreeness.md)

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (bar–cobar adjunction), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
