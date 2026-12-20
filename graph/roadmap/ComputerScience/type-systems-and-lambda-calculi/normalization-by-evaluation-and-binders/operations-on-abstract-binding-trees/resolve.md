# Name resolution

For names with decidable equality, an occurrence refers to the first
slot in `env` carrying its name, or stays free if there is no such slot. Each argument adds its
binder names in order before the surrounding scope, allowing inner names to shadow outer ones.
At the root, pass `Fin.elim0` to resolve in the empty surrounding scope.
