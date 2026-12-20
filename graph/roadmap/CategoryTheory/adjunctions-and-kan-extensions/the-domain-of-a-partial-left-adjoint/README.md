# The domain of a partial left adjoint

Given a functor $F:D\to C$, the domain of its partial left adjoint consists of those objects $X$ of $C$ for which $Y\mapsto\operatorname{Hom}_C(X,F(Y))$ is corepresentable. This means that some object $L$ of $D$ gives bijections $\operatorname{Hom}_D(L,Y)\cong\operatorname{Hom}_C(X,F(Y))$ natural in $Y$. No such object is required for inputs outside this domain.

## Idea

The test is local to X: one object may admit a universal arrow even if some other object prevents a left adjoint on all of C.

## Statements

- [The domain of a partial left adjoint](statement.md) — `CategoryTheory.Functor.leftAdjointObjIsDefined`.
