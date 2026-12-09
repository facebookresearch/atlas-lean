# Enhanced target collision resistance implies target collision resistance

Keys are
uniform in a finite nonempty bitstring key space; their lengths are polynomially bounded,
as for the source's efficiently generated keys. Both notions quantify over uniform PPT
two-stage algorithms with arbitrary polynomially many fair bits, unary security parameter,
and saved state. The enhanced winning event permits changing the key, message, or both.
The conclusion is `TargetCollisionResistant` for this PPT class and uniform family. The
proof uses `ppt_tcrToEtcr` and `etcrAdvantage_tcrToEtcr`.

## Sources

- S. Halevi and H. Krawczyk, "Strengthening Digital Signatures via Randomized Hashing", Advances in Cryptology – CRYPTO 2006, Springer, 2006, pp. 41–59.
