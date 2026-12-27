# Modular exponentiation is correct up to reduction

For natural numbers $a$, $b$, $n$, including $b = 0$ and $n = 0$ (with the convention $r \bmod 0 = r$; dropping $n > 0$ is derived here), the value $r$ returned by modular exponentiation on base $a$,
exponent $b$ and modulus $n$ satisfies $r \bmod n = a^b \bmod n$.
