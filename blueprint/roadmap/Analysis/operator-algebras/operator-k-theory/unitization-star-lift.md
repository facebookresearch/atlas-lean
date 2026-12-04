# The star-preserving lift out of a unitization

Let $R$ be a commutative semiring with a star-ring structure. Let $A$ be a nonunital semiring with a star-ring structure and an $R$-module structure whose scalar action commutes with multiplication and satisfies the scalar-tower law. Let $C$ be a unital $R$-algebra with a star-ring structure and scalar-star compatibility. The star lift is an equivalence from multiplicative $R$-linear star-preserving maps $A\to C$, without a unit requirement, to unital $R$-algebra maps $\operatorname{Unitization}(R,A)\to C$ preserving its coordinatewise star. It extends $\varphi$ by $(r,a)\mapsto\operatorname{algebraMap}_{R,C}(r)+\varphi(a)$; its inverse restricts to the coefficient copy.

## Sources

- Mathlib at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Unitization.lean), variables in StarAlgHom, lines788–800; definition starLift, lines805–814.
