# Lower bound for a 1.001-approximation of Fréchet distance

Assume SETH′: CNF-SAT on $N$ variables and $M$ clauses has no algorithm running in $O^*((2-\eta)^N)$ time for any fixed $0<\eta<1$, where $O^*$ suppresses polynomial factors in $N,M$. Each clause is given by sets of positive and negative variable indices, so each signed literal occurs at most once per clause. Let $n$ be the larger vertex count of two planar polygonal curves. Fix either continuous Fréchet distance (with pauses) or discrete Fréchet distance (with simultaneous advances allowed), and write $D$ for that distance on the input. For no constant $\delta>0$ is there an $O(n^{2-\delta})$-time algorithm that always returns a number $A$ satisfying

$$
D\le A\le1.001\,D.
$$

## Proof sketch

Bringmann's reduction produces curves with $O(M2^{N/2})$ vertices apiece. On a satisfiable instance the approximation is at most $1.001$; on an unsatisfiable one it is strictly larger. For sufficiently small fixed $\delta>0$, the resulting SAT algorithm would run in $O^*(2^{(1-\delta/2)N})$ time, contradicting SETH′.

## Depends on

- [The CNF-SAT hypothesis SETH′](cnf-sat-hypothesis.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

- [The CNF-SAT gap reduction to Fréchet distance](cnf-sat-gap-reduction.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), abstract and §1, “Extensions”; §2, “Satisfiability” (the clause convention); §3.1, “Proof of Theorem 1.1, discrete case”, and §3.2, Lemmas 3.7 and 3.9 (balanced reduction for approximation).
