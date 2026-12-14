# Banding probability

The probability `1 - (1 - s ^ r) ^ b` that `b` bands of `r` rows
of independently drawn hashes make a pair a candidate when each hash makes it collide with
probability `s`. It is `0` for `b = 0`, and `1` for `r = 0` and `b ≥ 1`.
