# Pazuki's lemma on logarithmic errors

**Pazuki's lemma on logarithmic errors** (Lemma 5.7). Let $b \ge 1$ and $a$ be real numbers,
and let $c \ge 2$ be a real number with $|a - b| \le c \log(2 + a)$. Then

$$|a - b| \le \tilde c \log(2 + \min\{a, b\}), \qquad
\tilde c = \frac{c \log(6 + 2c \log(2c) - 2c)}{\log 3},$$

where $\tilde c$ is `Pazuki.lemma57Constant c`.

Pazuki also assumes $a \ge 1$; the statement does not need it. It holds for every real $a$,
with Mathlib's `Real.log`, for which $\log x = \log |x|$ (and $\log 0 = 0$): for $a \le -2$ the
logarithms $\log(2 + a)$ and $\log(2 + \min\{a, b\})$ are read this way. For $a > -2$, which
contains Pazuki's range $a \ge 1$, they are the usual logarithms.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, Lemma 5.7 and its proof, read in arXiv:0907.1458v2, p. 20.
