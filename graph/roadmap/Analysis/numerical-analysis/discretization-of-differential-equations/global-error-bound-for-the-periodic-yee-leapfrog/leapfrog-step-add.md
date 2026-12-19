# Leapfrog Step add

On the periodic grid $j \in \{0, \dots, N - 1\}$ with $j^+ = (j + 1) \bmod N$, write $(D_+ w)_j = (w_{j^+} - w_j)/h$, with real division by zero equal to $0$, and let $D_+^{\mathsf T}$ be the transposed operator. For real $h, c, \Delta t$, the leapfrog step sends a pair $(u, v)$ of real grid functions to $S(u, v) = (u + c\,\Delta t\, D_+ v',\ v')$ with $v' = v - c\,\Delta t\, D_+^{\mathsf T} u$. This map is additive: $S(p + q) = S(p) + S(q)$ for any two pairs $p, q$ of real grid functions.
