# Module Obj

An internal module over the ring object `R` is an additive commutative group object with a
unital associative scalar action satisfying both internal distributivity laws.
The native parent `AddGrpObj X` provides zero, addition and negation with the unit,
associativity and additive-inverse laws. `IsCommAddMonObj X` requires addition to commute.
The native parent `ModObj R X` provides the unital and associative `R`-action. The
additional
axioms `smul_add` and `add_smul` distribute that action over addition of vectors and of
scalars, respectively.
