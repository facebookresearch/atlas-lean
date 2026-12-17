# Of Coherent Unit

A monad with underlying functor `F`, unit `η`, and multiplication
`μ.app X = inv (η.app (F.obj X))`, when `F.map (η.app X) = η.app (F.obj X)`
and every image unit is invertible.
