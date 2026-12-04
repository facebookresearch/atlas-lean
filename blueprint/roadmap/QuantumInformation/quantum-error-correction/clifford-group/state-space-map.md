# Gates act on stabilizer states through their tableaux

Let `U` be unitary (`hU`) and let
`f : PauliGroup n → PauliGroup n` satisfy `U * toMatrix P = toMatrix (f P) * U` for every `P`
(`hf`). Then for every tableau `T`, the joint `+1` eigenspace of the rows of `T.map f` is the
image under `U` of the joint `+1` eigenspace of the rows of `T`: if `v` is fixed by every row of
`T`, then `U v` is fixed by every row of `T.map f`, and every vector fixed by the rows of
`T.map f` arises this way.
