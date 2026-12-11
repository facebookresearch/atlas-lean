# Quadratic Residuosity Assumption

The quadratic residuosity assumption for a family of modulus distributions. Valid sampled
keys have distinct odd prime factors and a pseudosquare `y`. Modulus bit lengths grow at least
as the security parameter and are polynomially bounded in it. Every uniform polynomial-time
bitstring distinguisher, using any polynomial number of independent fair random bits, has
negligible advantage. Only the modulus, challenge and unary parameter are public; `y` and the
factorization are hidden.

This defines a computational assumption; it does not assert its truth. The family and its
validity and size conditions make explicit the asymptotic convention in Katz and Lindell,
*Introduction to Modern Cryptography*, 3rd edition, 2020.
