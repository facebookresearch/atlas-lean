# CNF-SAT reduces to the Fréchet distance with a constant gap

For sequences $p = (p_1, \dots, p_n)$ and $q = (q_1, \dots, q_m)$ of points in the plane, let $\pi_p : [0, 1] \to \mathbb R^2$ be the polygonal curve with $\pi_p((i - 1)/(n - 1)) = p_i$ for $i = 1, \dots, n$, affine between consecutive such times (the constant curve at $p_1$ when $n = 1$), and define $\pi_q$ likewise; let $d_F(\pi_p, \pi_q)$ be their [Fréchet distance](../frechet-distance-of-curves.md), and $d_{dF}(p, q)$ the [discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md) of $p$ and $q$. A [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md) on the variables $x_1, \dots, x_N$ has clauses of the form $\bigvee_{i \in I} x_i \vee \bigvee_{i \in J} \neg x_i$ with $I, J \subseteq \{1, \dots, N\}$.

**Theorem (Bringmann).** There is an algorithm on the [word-RAM](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md), with words of $O(N + \log M)$ bits, that, given a CNF formula $\varphi$ with an even number $N \ge 2$ of variables and $M \ge 1$ clauses, constructs in time $O(N M 2^{N/2})$ two sequences $p$ and $q$ of points in the plane with rational coordinates, each of length $O(M 2^{N/2})$, such that:

- for satisfiable $\varphi$: $d_{dF}(p, q) \le 1$ and $d_F(\pi_p, \pi_q) \le 1$;
- for unsatisfiable $\varphi$: $d_{dF}(p, q) \gt 1.001$ and $d_F(\pi_p, \pi_q) \gt 1.001$.

## Remarks

The source's claims beyond the statement above. The source states, without proof, that its construction also gives a reduction from the [orthogonal vectors problem](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md) to the Fréchet distance (§1, p. 5).

## Depends on

- [Fréchet distance of curves](../frechet-distance-of-curves.md)
- [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md): for the construction; its length and running time are counted from it.
- [Discrete Fréchet distance of the curves of Bringmann's reduction](discrete-frechet-distance-of-the-curves-of-bringmanns-reduction.md): for the discrete distances.
- [Fréchet distance of the curves of Bringmann's reduction](frechet-distance-of-the-curves-of-bringmanns-reduction.md): for the continuous distances.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: the Fréchet distances, traversals and the clause convention (§2, p. 6); the reduction, Lemmas 3.1 to 3.5 and the proof of Theorem 1.1 in the discrete case (§3.1, pp. 7–9); the continuous case, Lemmas 3.6 to 3.9 and Claim 3.8 (§3.2, pp. 10–11); the remark on orthogonal vectors (§1, p. 5). Conventions: the source defines the Fréchet distance through continuous non-decreasing surjective traversals (§2, p. 6). <https://arxiv.org/abs/1404.1448v2>
