# Encode Transcript

The bit encoding of a transcript: three unary headers, for `ℓ`, `n` and the bit width, each
a run of `true` closed by `false`; then the modulus `p`, the matrix entries row by row, and the
output vector, each value in `bitLength` bits, least significant bit first.
