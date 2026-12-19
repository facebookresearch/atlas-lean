# Integrality under an injective algebra homomorphism

Let $R$ be a commutative ring with identity. Let $A,B$ be rings with identity equipped with $R$-algebra structures, not necessarily commutative as rings. If $i:A\to B$ is an injective $R$-algebra homomorphism and $x\in A$, then

$$
i(x)\text{ is integral over }R\quad\Longleftrightarrow\quad x\text{ is integral over }R.
$$

Integrality here means vanishing of a monic polynomial over $R$, with its coefficients sent into the relevant algebra by the structure map.

## Sources

- Mathlib, [`isIntegral_algHom_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean#L82-L84 "isIntegral_algHom_iff"). For the conventions in the statement: [`IsIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Defs.lean#L53-L54 "IsIntegral"), [`RingHom.IsIntegralElem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Defs.lean#L39-L40 "RingHom.IsIntegralElem").
