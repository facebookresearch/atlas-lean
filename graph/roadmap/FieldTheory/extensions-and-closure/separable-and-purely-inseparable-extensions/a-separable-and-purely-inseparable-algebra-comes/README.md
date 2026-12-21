# A separable and purely inseparable algebra comes from its base

Let $F$ be a commutative ring and $E$ a ring with an $F$-algebra structure. Suppose the algebra is purely inseparable: all elements of $E$ are integral over $F$, and every element separable over $F$ lies in the image of $F\to E$. If the algebra is also separable, meaning that the minimal polynomial over $F$ of each element of $E$ is coprime to its derivative, then $F\to E$ is surjective. The assertion does not require injectivity or that the rings are fields.

## Idea

Apply the defining implication of pure inseparability to an arbitrary element of the larger ring. Separability supplies its premise, so that element belongs to the image of the base. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L156 "IsPurelyInseparable.surjective_algebraMap_of_isSeparable").

## Statements

- [Surjectivity when a purely inseparable algebra is separable](surjectivity-when-a-purely-inseparable-algebra-i.md) — `IsPurelyInseparable.surjective_algebraMap_of_isSeparable`.
