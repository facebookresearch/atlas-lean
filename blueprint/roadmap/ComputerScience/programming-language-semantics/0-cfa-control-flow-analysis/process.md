# Processing a constraint

`s.process n c` processes the constraint `c` by the source's
rule, with fuel `n` for propagation: for `mem t x` it adds the token `t` to `x` and propagates;
for `cond t x y z` it calls `addEdge y z` and propagates if `t ∈ x.sol`, and otherwise adds the
pair `(y, z)` to `x.cond(t)`.
