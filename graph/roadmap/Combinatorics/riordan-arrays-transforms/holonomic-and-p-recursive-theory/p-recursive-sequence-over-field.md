# P-recursive sequence over a field

Let $K$ be a field and $d \in \mathbb N$. A sequence $a = (a_n)_{n \ge 0}$ with entries in $K$ is **P-recursive** (or **polynomially recursive**) **of order at most $d$** if there exist polynomials $P_0, P_1, \dots, P_d \in K[X]$, not all zero, such that

$$
\sum_{i=0}^d P_i(n)a_{n+i}=0
$$

for every natural number $n$, where each $P_i\in K[X]$ is evaluated at the natural number $n$ mapped into $K$. The sequence is **P-recursive** if it is P-recursive of order at most $d$ for some $d \in \mathbb N$.

## Related topics

- [P-recursiveness in prime characteristic](is-precursive-of-order-zero-of-char-p.md): over a field of prime characteristic every sequence is P-recursive of order at most zero.
- [Finite changes preserve a P-recursive order bound](is-precursive-of-order-of-forall-ge-eq.md): changing finitely many terms keeps a sequence P-recursive of order at most $d$.
- [P-recursive sequences](../../../NumberTheory/linear-recurrences/recurrence-theory/is-precursive-sequence.md): a sequence of integers is P-recursive of order $r$ with integer coefficient polynomials $P_0, \dots, P_r$ when $P_0(n)\,u_n = \sum_{i=1}^{r} P_i(n)\,u_{n-i}$ for every $n \ge r$.
- [C-finite polynomial sequences](../sequence-transforms/is-cfinite-sequence.md): a sequence in $\mathbb Z[\sigma]$ is C-finite when, for some $k$, $N$ and $p_1, \dots, p_k \in \mathbb Z[\sigma]$, $a_{n+k+1} = \sum_{i=1}^{k} p_i\,a_{n+i}$ for every $n \ge N$.

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (Definition 1.3, p. 176, for sequences in $\mathbb C$; the arbitrary-field formulation is given here), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Chapter 6 (§6.4, Definition 6.4.1), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.1), <https://doi.org/10.1007/978-3-7091-0445-3>.
