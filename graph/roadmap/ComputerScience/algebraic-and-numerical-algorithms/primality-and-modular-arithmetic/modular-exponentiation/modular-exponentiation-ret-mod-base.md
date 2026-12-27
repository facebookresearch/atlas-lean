# Modular exponentiation with a reduced base

For natural numbers $a$, $b$, $n$ (with the convention $r \bmod 0 = r$; dropping $n > 0$ is derived here), the value $r$ returned by modular exponentiation on base $a$, exponent $b$ and
modulus $n$ satisfies $r \bmod n = (a \bmod n)^b \bmod n$.
