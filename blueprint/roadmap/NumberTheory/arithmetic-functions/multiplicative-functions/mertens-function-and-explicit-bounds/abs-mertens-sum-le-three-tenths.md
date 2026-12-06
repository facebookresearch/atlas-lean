# Elementary linear bound for the Mertens function

Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ be the summatory Möbius function
(`mertensSum`). For every real $x \ge 40$, $|M(x)| \le 0.3 x$.

The proof pairs each odd integer $m \le \lfloor x \rfloor / 2$ with $2m$ (using
$\mu(2m) = -\mu(m)$ and $\mu(4k) = 0$) so that $M(x)$ reduces to the sum of $\mu(n)$ over
odd integers $n \in (\lfloor x \rfloor / 2, \lfloor x \rfloor]$, of which there are at most
$\lfloor x \rfloor / 4 + 2$.
