# Factoring RSA moduli that share a prime

The gcd of two natural numbers is computable
in polynomial time in the length of their binary encodings. The input encoding tags the bits
of each component using Mathlib's product encoding; the output uses its binary natural-number
encoding. If two RSA moduli are `p * q₁` and `p * q₂`, where `p`, `q₁` and `q₂` are prime and
`q₁ ≠ q₂`, their gcd is `p`, and division by it recovers `q₁` and `q₂`. The existing RSA key
model requires distinct prime factors within each key. Consequently pairwise gcds factor keys
whose low-entropy generation repeats a prime with distinct remaining prime factors.

## Sources

- N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman, "Mining Your Ps and Qs: Detection of Widespread Weak Keys in Network Devices", Proceedings of the 21st USENIX Security Symposium, 2012, Sections 2.1 and 3.3.
