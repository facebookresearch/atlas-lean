# Per Token Perplexity

Form the prefix–target sample with `heldOutTokenSample`. Return `none` if it is empty. Otherwise
return `some (2^H)`, where `H` is the model's cross-entropy loss in bits on that sample and
`2^∞ = ∞`.
