# Pazuki's lemma on logarithmic errors

Let $a$ and $b \ge 1$ be real numbers, and suppose that there is a real number $c \ge 2$ with

$$|a - b| \le c \log(2 + a).$$

Then

$$|a - b| \le \tilde c \log(2 + \min\{a, b\}), \qquad \tilde c = \frac{c \log(6 + 2c \log(2c) -
2c)}{\log 3}.$$

Pazuki also assumes $a \ge 1$; the statement does not need it. It holds for every real $a$, with the
logarithm extended by $\log x = \log |x|$ for $x \ne 0$ and $\log 0 = 0$: for $a \le -2$ the
logarithms $\log(2 + a)$ and $\log(2 + \min\{a, b\})$ are read this way. For $a > -2$, which
contains Pazuki's range $a \ge 1$, they are the usual logarithms.

Proof: as $2c \ge 4 > e$, the number $d = 2c \log(2c) - 2c$ is nonnegative, and $\tilde c \ge c$,
since $\log(6 + d) \ge \log 3$. If $a \le b$, the hypothesis forces $\log(2 + a) \ge 0$, and
$|a - b| \le c \log(2 + a) \le \tilde c \log(2 + a)$. If $a > b$, then $2 + a > 0$, and
$\log t \le t - 1$ at $t = (2 + a)/(2c)$ gives $c \log(2 + a) \le \frac{a}{2} + c \log(2c) - c + 1$;
with the hypothesis this gives $2 + a \le 2(2 + b) + d$. For all $y \ge 3$ and $d \ge 0$ one has
$\log(2y + d) \le \frac{\log(6 + d)}{\log 3} \log y$; with $y = 2 + b$ this gives
$|a - b| \le c \log(2(2 + b) + d) \le \tilde c \log(2 + b)$.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Lemma 5.7, p. 43, with its proof; the numbering agrees with
  arXiv:0907.1458v2.
