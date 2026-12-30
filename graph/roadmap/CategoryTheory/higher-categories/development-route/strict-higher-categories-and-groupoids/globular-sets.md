# Globular sets

A *globular set* $X$ consists of a set $X_n$ for every integer $n \ge 0$, whose elements are the $n$-cells of $X$, and of maps

$$
s, t \colon X_{n+1} \to X_n \qquad (n \ge 0),
$$

the *source* and the *target*, such that $s(s(x)) = s(t(x))$ and $t(s(x)) = t(t(x))$ for every $x \in X_{n+2}$.

For $p < n$ and $x \in X_n$ the *$p$-source* $s_p(x) \in X_p$ is the result of applying $s$ exactly $n - p$ times, and the *$p$-target* $t_p(x) \in X_p$ that of applying $t$ exactly $n - p$ times; put $s_n(x) = t_n(x) = x$. By the two identities, a composite of $n - p \ge 1$ source and target maps $X_n \to X_p$ is $s_p$ if the last map applied is $s$, and $t_p$ if it is $t$.

A *map of globular sets* $f \colon X \to Y$ is a family of maps $f_n \colon X_n \to Y_n$ with $f_n(s(x)) = s(f_{n+1}(x))$ and $f_n(t(x)) = t(f_{n+1}(x))$ for all $n \ge 0$ and $x \in X_{n+1}$.

For $m \ge 0$ an *$m$-globular set* and its maps are defined in the same way with cells of dimensions $0, \dots, m$ only.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion first finds the locator of the definition in Section 1.4 of Leinster's book and compares its conventions for iterated sources and targets with those above.

## Sources

- T. Leinster, *Higher Operads, Higher Categories*, Cambridge University Press, 2004, Section 1.4 (not read; unverified).
