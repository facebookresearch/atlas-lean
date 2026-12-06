# Transducer

A complete register transducer, indexed by the exact register equality profile.

A profile is the set of registers equal to the current datum. It denotes the Boolean test
requiring equality at precisely those registers and inequality at every other register.
These tests partition all valuations and data, so the total function `transition` permits
arbitrary deterministic comparison-dependent branching.
