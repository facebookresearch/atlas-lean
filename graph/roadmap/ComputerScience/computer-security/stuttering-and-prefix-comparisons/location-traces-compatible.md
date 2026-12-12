# Location traces compatible up to stuttering and prefixing

A cutoff `some n` keeps
indices `0` through `n` inclusive; `none` allows every index. At each location `x`, project to
classes of `lowValue x` and collapse each block of consecutive equal classes to one class.
The two collapsed sequences must agree at every index they both have, regardless of how
many observations either has left. Equivalently, the collapsed projections of any two finite
prefixes at that location are prefix-comparable. In particular, an infinite constant tail adds
no further observation after its first class. The prefix direction can vary by location.

See Zdancewic and Myers, *Observational Determinism for Concurrent Program Security*, §2.4.
