# Avl Join R

AVL `joinR` (`StronglyJoinableAVL.thy`): descend the right spine of `l`.
The `Leaf` case is dead code: `joinR` is only called when
`ht l > ht r + 1`, which `Leaf` cannot satisfy.
