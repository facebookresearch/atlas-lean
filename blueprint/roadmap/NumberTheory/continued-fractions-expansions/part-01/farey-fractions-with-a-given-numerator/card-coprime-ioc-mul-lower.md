# Coprime count above a multiple

For `0 < h` and `k * h ≤ n`, the number of integers
`b` coprime to `h` with `k * h < b ≤ n` equals
`n * φ(h) / h - k * φ(h) - ∑_{d ∣ h} μ(d) * ((n mod d) / d)`, where `φ` is Euler's totient
function and `μ` the Möbius function; the term `k * φ(h)` counts the first `k` complete
blocks.
