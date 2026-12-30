# A positive Lyapunov exponent is undecidable in the Hénon family

Fix a sufficiently small $b_0 > 0$. For $(a,b) \in (0,2] \times (-b_0,b_0)$ let $H_{a,b} : \mathbb R^2 \to \mathbb R^2$ be the Hénon map

$$
H_{a,b}(x,y) = (1-a x^2+y,bx).
$$

For a critical point $z_0$ in the sense of Benedicks and Carleson, the exponent in Theorem A is

$$
\lambda(H_{a,b}) = \limsup_{n \to \infty} \frac{1}{n}\log \|D H_{a,b}^n(z_0)(0,1)\|,
$$

where $D H_{a,b}^n$ is the derivative of the $n$th iterate and $\log 0 = -\infty$. Let $\exp^+(H)$ consist of the pairs in this parameter range for which $\lambda(H_{a,b}) > 0$.

**Theorem A (Hénon Lyapunov clause).** Arbieto and Matheus state that $\exp^+(H)$ is undecidable over $\mathbb R$: it and its complement in $\mathbb R^2$ cannot both be halting sets of Blum–Shub–Smale machines with real constants.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](../../../TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)
- [Halting domain of a Blum–Shub–Smale machine](../../../TheoryOfComputation/computability/blum-shub-smale-machine-execution/halting-domain.md)

## Proof depends on

- [Vertical exponent on the degenerate Hénon slice](vertical-exponent-on-the-degenerate-henon-slice.md)
- [A positive Lyapunov exponent is undecidable in the quadratic family](positive-lyapunov-exponent-quadratic.md)
- [Real intervals are Blum–Shub–Smale decidable](real-intervals-are-decidable.md)

## Expansion

Check the critical-point convention in the cited source at $b=0$. The linked comparison
uses $z_0=(0,0)$, or more generally any point mapped to $(1,0)$. To use it for the stated
parameter set, establish that the chosen critical point has this property, or justify a
separate comparison for that choice. The implication from Hénon positivity to quadratic
positivity alone does not identify the slice.

## Sources

- A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical systems", Foundations of Computational Mathematics 4 (2004), no. 3, https://doi.org/10.1007/s10208-003-0085-y; read in arXiv:math/0212101v2 (Theorem A in the introduction, the definitions and Proposition 2.5 in Section 2, and the proof of Theorem A in Section 3 of arXiv:math/0212101v2).
