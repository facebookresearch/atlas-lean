# The domain of a partial left adjoint

Given a functor $F:D\to C$, the domain of its partial left adjoint consists of those objects $X$ of $C$ for which $Y\mapsto\operatorname{Hom}_C(X,F(Y))$ is corepresentable. This means that some object $L$ of $D$ gives bijections $\operatorname{Hom}_D(L,Y)\cong\operatorname{Hom}_C(X,F(Y))$ natural in $Y$. No such object is required for inputs outside this domain.

Source: Mathlib, [`CategoryTheory.Functor.leftAdjointObjIsDefined`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/PartialAdjoint.lean#L49 "CategoryTheory.Functor.leftAdjointObjIsDefined").
