# The rejection-chains algorithm

Fix a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md) with true lists and quotas $(P, q)$, let $\mu$ be the outcome of the [student-optimal stable mechanism](the-student-optimal-stable-mechanism.md) for $(P, q)$, let $c$ be a college and $B^1_c \subseteq \mu(c)$. The *rejection-chains algorithm* with input $B^1_c$ starts from $\mu$ and the applications made while running the SOSM:

1. *Initialization.* College $c$ rejects every student of $B^1_c$. Set $i = 0$.
2. Increase $i$ by one. If $B^i_c = \varnothing$, stop. Otherwise let $s$ be the $P_c$-least student of $B^i_c$ and set $B^{i+1}_c = B^i_c \setminus \{s\}$. Then repeat the following *round $i$*:
    - if $s$ has applied to every college she finds acceptable, end the round and return to step 2;
    - otherwise let $c'$ be her $P_s$-best college among those she has not yet applied to, while running the SOSM or earlier in this algorithm. If $c' = c$, stop: the algorithm *returns to* $c$;
    - if $c'$ finds $s$ unacceptable, or has no vacant position and prefers each of its current students to $s$, it rejects $s$, and the round continues with $s$;
    - otherwise $c'$ accepts $s$. If $c'$ was full, it rejects its $P_{c'}$-least student, who becomes the new $s$, and the round continues; if $c'$ had a vacant position, end the round and return to step 2.

The algorithm stops either at step 2 with $B^i_c = \varnothing$, when it *does not return to* $c$, or when some student would apply to $c$, when it *returns to* $c$.

## Depends on

- [The student-optimal stable mechanism](the-student-optimal-stable-mechanism.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.2, Algorithm 1; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
