# Lower bound for exact Fréchet distance

Assume SETH′: for no fixed $0<\eta<1$ can satisfiability of a CNF formula on $N$ variables with $M$ clauses be decided in time $O^*((2-\eta)^N)$, where $O^*$ suppresses polynomial factors in $N,M$. Each clause is given by sets of positive and negative variable indices, so each signed literal occurs at most once per clause. For every fixed $\delta>0$, there is no $O(n^{2-\delta})$-time algorithm for computing the exact continuous Fréchet distance of two planar polygonal curves, where $n$ is the larger number of vertices. The same lower bound holds for exact discrete Fréchet distance. The continuous traversals allow pauses; discrete traversals may advance either or both walkers at each step.

## Depends on

- [The CNF-SAT hypothesis SETH′](cnf-sat-hypothesis.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

- [The CNF-SAT gap reduction to Fréchet distance](cnf-sat-gap-reduction.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), abstract; §1, Theorem 1.1; §2, “Satisfiability” (the clause convention); §§3.1–3.2 (proof for both distances).
