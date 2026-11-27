# Pazuki's lemma on logarithmic errors

Let $a \ge 1$ and $b \ge 1$ be real numbers, and suppose that there is a real number $c \ge 2$ with

$$|a - b| \le c \log(2 + a).$$

Then

$$|a - b| \le \tilde c \log(2 + \min\{a, b\}), \qquad \tilde c = \frac{c \log(6 + 2c \log(2c) -
2c)}{\log 3}.$$

Pazuki's proof: the function $x \mapsto c \log(2 + x) - x/2$ is at most its value at $x = 2c - 2$
for $x \ge 1$, so $c \log(2 + a) \le \frac{a}{2} + c \log(2c) - c + 1$, and the hypothesis gives
$a \le 2b + 2c \log(2c) - 2c + 2$. Hence $|a - b| \le c \log(4 + 2b + 2c \log(2c) - 2c)$. For all
$y \ge 3$ and $d \ge 0$ one has $\log(2y + d) \le \frac{\log(6 + d)}{\log 3} \log y$; with $y = 2 + b$
and $d = 2c \log(2c) - 2c$, which is nonnegative as $2c \ge e$, this gives $|a - b| \le \tilde c
\log(2 + b)$. As $\tilde c \ge c$, the hypothesis also gives $|a - b| \le \tilde c \log(2 + a)$, and
the two bounds give the lemma.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Lemma 5.7, p. 43, with its proof; the numbering agrees with
  arXiv:0907.1458v2.
