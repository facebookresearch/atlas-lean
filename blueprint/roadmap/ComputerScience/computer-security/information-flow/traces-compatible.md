# Traces Compatible

Compare every pair of finite prefixes, independently at each location, up to stuttering
and prefixing. Bounds `some n` retain indices `0` through `n`; `none` admits every index.
An infinite constant tail adds no new class. Prefix direction may vary by location.
This relation need not be transitive: with equality observations, `[0, 1, 2]` and
`[0, 1, 3]` are each compatible with `[0, 1]`, but incompatible with each other.
See Zdancewic and Myers, *Observational Determinism for Concurrent Program Security*, §2.4.
