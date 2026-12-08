# Inequality derivation

A degree-$d$ certificate of $p \ge c$ from the real polynomial
inequalities $P$ consists of a free sum of squares $s$, a finite list (indexed by $\mathrm{Fin}(k)$)
of premise polynomials $a_i$ and sum-of-squares multipliers $q_i$, and the identity
$s+\sum_i a_i q_i=p-c$. Each $a_i$ must belong to $P$ or be $X_j^2-X_j$ or $X_j-X_j^2$ for some
$j$. The free summand and every individual product have total degree at most $d$; zero products
are allowed and contribute degree $0$ to the natural-valued measure. In the multiplier-bound
formulation, use the extended-degree convention $\deg 0=-\infty$, with $d-\deg 0=+\infty$.
Then $\deg q_i\le d-\deg a_i$ is automatic when either factor is zero. For nonzero factors,
$\deg(a_iq_i)=\deg a_i+\deg q_i$, so the two bounds agree. Zero products can also be dropped
without changing the identity. See Fleming, Kothari, and Pitassi, ECCC TR19-106 rev. 3,
Definition 3.54.
