# Evaluation as a right adjoint

Let C and D be categories. Assume D has coproducts indexed by each hom type Hom(a,b) of C. For any c of C, evaluation at c, from the category of functors C → D to D, is a right adjoint.

## Idea

Its left adjoint sends d to the diagram whose value at t is a copy of d for every arrow c → t, combined by coproduct. A map from this diagram is determined by the copy indexed by the identity at c.

## Statements

- [Evaluation as a right adjoint](statement.md) — `CategoryTheory.evaluationIsRightAdjoint`.
