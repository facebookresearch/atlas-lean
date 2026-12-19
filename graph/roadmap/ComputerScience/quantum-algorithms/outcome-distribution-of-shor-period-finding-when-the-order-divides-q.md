# Outcome distribution of Shor period finding when the order divides q

Let $f$ be a function from the naturals to a finite set with $f(a) = f(b)$ exactly when $a \equiv b \pmod r$, for example $a \mapsto x^a \bmod N$ for $x$ of order $r$ modulo $N$, as in the setting of the [Shor period-finding page](shor-period-finding-outcome-distribution-and-order-recovery.md), and suppose that $r$ divides $q$. Then, after the quantum Fourier transform on $q$ points, the measurement returns $(c, f(k))$, with $0 \le c < q$ and $0 \le k < r$,
with probability $1/r^2$ if $c$ is a multiple of $q/r$, that is $c = dq/r$ for some $0 \le d < r$, and with probability $0$ otherwise.

## Sources

- P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer*, SIAM J. Computing 26(5) (1997); arXiv:quant-ph/9508027, Section 5 (the outcome probabilities; the case in which $r$ divides $q$ is the exact special case). Background reference. <https://arxiv.org/abs/quant-ph/9508027>
