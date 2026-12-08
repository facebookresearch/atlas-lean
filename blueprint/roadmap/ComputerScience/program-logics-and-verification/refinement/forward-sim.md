# Forward Sim

A forward simulation from `concrete` to `abstract` over the same operations: a
predicate `J` on concrete states and a map `alpha` from concrete states satisfying `J`
to abstract states, such that every concrete initial state satisfies `J` and maps to an
abstract initial state, and every concrete step from a `J` state stays in `J` and maps
to an abstract step with the same operation, argument and result.
