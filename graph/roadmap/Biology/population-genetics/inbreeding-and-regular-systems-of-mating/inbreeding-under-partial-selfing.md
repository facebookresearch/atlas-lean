# Inbreeding coefficient under partial self-fertilization

Consider an infinite hermaphroditic population without selection in which, every generation, each
individual is produced by self-fertilization with probability $S \in [0, 1]$ and otherwise by random
outcrossing, the two parents of an outcrossed individual being distinct and unrelated (so its two gene
copies are never identical by descent through the previous generation). Let $F_t$ be the inbreeding
coefficient of an individual of generation $t$ relative to a base population at $t = 0$. The model's
recursion is

$$F_{t+1} = \frac{S}{2} (1 + F_t) \qquad (t \ge 0).$$

For every real sequence satisfying this recursion with $F_0 \in [0, 1]$:

- for complete selfing ($S = 1$), $1 - F_t = 2^{-t} (1 - F_0)$, so $F_t \to 1$;
- for $0 \le S < 1$, the recursion has the unique fixed point $F^* = S/(2 - S)$, and
  $F_t - F^* = (S/2)^t (F_0 - F^*)$, so $F_t \to F^*$ geometrically.

## Sources

- For complete selfing and the first-step argument only: J. Felsenstein,
  [*Theoretical Evolutionary Genetics*](https://felsenst.github.io/pgbook/pgbook.pdf)
  (GENOME 562 course text, University of Washington, December 2019), Section V.9,
  equations (V-21)–(V-24), pp. 231–232 (not read; unverified).
  The partial-selfing recursion is a model assumption here; its consequences are derived here.
