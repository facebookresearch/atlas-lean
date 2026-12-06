# States

A state pairs a local store `l`, mapping variables to values,
with a heap `m`, mapping pointers to values. Both are partial maps, written as
option-valued functions; finiteness is the predicate `State.Finite`. The
language's states are the finite ones, packaged as `FinState`.
