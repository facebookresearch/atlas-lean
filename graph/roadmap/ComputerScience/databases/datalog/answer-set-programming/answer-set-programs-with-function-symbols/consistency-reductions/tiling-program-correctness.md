# Recurring tilings and answer sets of the tile program

A [tiling system](recurring-solutions.md) $\mathcal T=(T,H_I,V_I,t_0)$ has a recurring solution if and only if its [program](tiling-program.md) $P_{\mathcal T}$ has an [answer set](../answer-sets-of-normal-programs.md).

## Proof sketch

Given a recurring solution $f$, put $d_i=s^i(c_0)$ for $i\in\mathbb N$. The answer set exhibited in the proof is

$$
\{\mathrm{Dom}(d_i),\mathrm{Below}_{t_0}(d_i):i\in\mathbb N\}
\;\cup\;\{\mathrm{Tile}_{f(i,j)}(d_i,d_j):i,j\in\mathbb N\}.
$$

The domain and tile rules support the domain and tile atoms. No chosen neighbor pair violates a constraint. Infinitely many occurrences of $t_0$ in the first column give support for each $\mathrm{Below}_{t_0}$ atom by the two rules for that predicate.

Conversely, an answer set supplies one tile at every pair of domain positions. The two neighbor constraints exclude the incompatible pairs. The rules for $\mathrm{Below}_{t_0}$ require every position in the first column to be below an occurrence of $t_0$, as required for recurrence.

## Depends on

- [Recurring solutions of a tiling system](recurring-solutions.md)
- [The program of a tiling system](tiling-program.md)
- [Answer sets of normal programs with function symbols](../answer-sets-of-normal-programs.md)

## Proof depends on

None beyond the statement prerequisites: the two directions above check the program's rules against the answer-set conditions.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3.2, Lemma 2 and the explanation of rules (3)–(9), pp. 3388–3389; [arXiv:2405.15794v1](https://arxiv.org/abs/2405.15794v1), Appendix B.2, the proofs in both directions.
