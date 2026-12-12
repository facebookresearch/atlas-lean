# Selection by the finite Naples rule

Let $k$ be the backward search limit, let $O$ be
an occupied list, and suppose the preferred spot satisfies $1 \le a \le n$. If the car parks
at $s$, then $s$ is vacant ($s \notin O$), $1 \le s \le n$, and $a - k \le s$. For each
vacant spot $t$ with $1 \le t \le n$ and $a - k \le t \le a$, we have $t \le s \le a$.
For each vacant spot $t$ with $a < t \le n$, we have $s \le t$. If the car cannot park,
then every vacant spot $t$ with $1 \le t \le n$ satisfies $t < a - k$.

## Sources

- J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez, *Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024), Article A44, Section 1.
