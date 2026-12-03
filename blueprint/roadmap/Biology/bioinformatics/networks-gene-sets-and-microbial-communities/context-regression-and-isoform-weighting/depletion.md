# Depletion

Start at `C₀ = 0` and visit the list head first, from the most distal site to the most
proximal. At site `i` with score `vᵢ` and affected fraction `aᵢ`, set
`Cᵢ = Cᵢ₋₁ + (1 − 2 ^ vᵢ) · (aᵢ − Cᵢ₋₁)`; return `Cₙ`. The biological interpretation assumes
nested site-bearing populations on tandem 3′-UTR isoforms, not arbitrary overlaps.
