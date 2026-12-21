# Transport of monoidal structure

For an equivalence $E:C\simeq D$ with chosen quasi-inverse $U$ and monoidal structure on $C$, transport gives a monoidal structure on $D$. Writing $I_C$ for the tensor unit of $C$, the transported unit is $E(I_C)$ and its tensor on $X,Y$ is $E(UX\otimes UY)$; the constraints are carried across the equivalence using its unit and counit.

Source: Mathlib, [`CategoryTheory.Monoidal.transport`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Transport.lean#L160 "CategoryTheory.Monoidal.transport").
