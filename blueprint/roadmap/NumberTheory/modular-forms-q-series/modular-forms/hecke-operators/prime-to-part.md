# Prime To Part

The part of $n$ prime to $N$, $\prod_{p \nmid N} p^{v_p(n)}$; for $n = 0$ it is $1$. For
$n \neq 0$ it is the largest divisor of $n$ prime to $N$: it divides $n$ (`primeToPart_dvd`), is
prime to $N$ (`coprime_primeToPart`), and every divisor of $n$ prime to $N$ divides it
(`dvd_primeToPart`).
