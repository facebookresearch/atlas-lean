# Root multiplicity under a regular scaling factor

Let $R$ be a commutative ring with identity, and suppose that multiplication by $s\in R$ is injective on $R$. For $a\in R$ and $p\in R[X]$, write $m_a(p)$ for the root multiplicity at $a$: for $p\ne0$ it is the greatest integer $k\geq0$ such that $(X-a)^k$ divides $p$; put $m_a(0)=0$. Then

$$m_{sa}(S_s(p))=m_a(p).$$

Regularity is required of the scalar $s$, not of the point $a$ or the coefficients of $p$.

## Sources

- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for the list of complex roots with repetitions before and after dilation by a nonzero scalar. The multiplicity identity over a commutative ring assumes injectivity of multiplication by the scale, not that it is a unit.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.rootMultiplicity_scaleRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L336 "Polynomial.rootMultiplicity_scaleRoots").
