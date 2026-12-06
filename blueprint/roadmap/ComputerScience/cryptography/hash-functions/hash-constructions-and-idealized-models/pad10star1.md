# Pad10star1

Multi-rate padding at positive rate `r` (FIPS PUB 202 §5.1, Algorithm 9). Append two one
bits separated by the least nonnegative number of zeros that aligns the padded length.
Only the modular zero count is shared with length-field padding; the final bit is always one.
