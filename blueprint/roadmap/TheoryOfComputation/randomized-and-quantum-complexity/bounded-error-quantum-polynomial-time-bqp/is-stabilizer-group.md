# Is Stabilizer Group

A subgroup `S` of the `n`-qubit Pauli group is a *stabilizer group* when it is abelian
and does not contain `-I`. The element `-I` is `⟨2, 0, 0⟩`: `PauliGroup.toMatrix` sends it
to `Complex.I ^ (2 : ZMod 4).val • 1 = -1`.
