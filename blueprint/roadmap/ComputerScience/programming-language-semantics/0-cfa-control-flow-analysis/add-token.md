# Adding a token

`s.addToken t x` adds the token `t` to `x.sol` and the pair `(t, x)` to
the worklist, unless `t` is already in `x.sol`, in which case the state is unchanged.
