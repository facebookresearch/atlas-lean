# Group Family Algorithms

Candidate algorithms of a group family with descriptions `d : D` and groups `G d`: an
element encoding `encode d : G d → List Bool`; a sampler `sample` taking the unary security
parameter and random bits to a description, with `randomBits` the polynomial number of random
bits; the public generator encoding `generator d` and order `order d`; and multiplication,
inversion and equality test on encoded elements (`multiply`, `invert`, `equal`). No efficiency
or correctness is required here; `cyclicGroupFamily` states both.
