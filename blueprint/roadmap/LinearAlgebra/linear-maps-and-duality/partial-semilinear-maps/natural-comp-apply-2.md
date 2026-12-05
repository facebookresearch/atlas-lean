# Natural Comp apply

For partial semilinear maps B:E⇀F and A:F⇀G over semirings with a composition triple,
the natural composite evaluates as A(B(x)), using the supplied domain witnesses.

## Context

Let R,S,T be semirings, σ:R→S and τ:S→T homomorphisms, and ρ:R→T a homomorphism with RingHomCompTriple σ τ ρ. For semimodules E,F,G over the respective semirings and partial maps B:D_B⊆E→F and A:D_A⊆F→G, the natural domain is {x∈D_B:B(x)∈D_A}. Its value is A(B(x)), with ρ-semilinearity supplied by the composition triple. The domain is the inverse-image submodule inside D_B, included into E.
