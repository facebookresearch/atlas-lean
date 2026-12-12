# A satisfying assignment gives a width-one discrete traversal

Let $P_1,P_2$ be Bringmann's two planar curves for a CNF formula with at least one clause, built by listing all assignments to each of two complementary sets of variables. If a pair of assignments to those sets together satisfies the formula, then $d_{dF}(P_1,P_2)\le1$, where a discrete traversal may advance on both curves in the same step.

## Proof sketch

Bringmann waits at $s_2$ while the first walker reaches the $s_1$ of the chosen first gadget, then waits there while the second walker reaches the $r_2$ of the chosen second gadget. The walkers visit the two assignment starts and then the matching clause points in parallel. At each clause at least one of the two partial assignments makes a literal true. The first walker can now reach $t_1$ and wait there while the second finishes; waiting at $t_2$ lets the first finish as well.

## Depends on

- [Satisfiability of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

- [Vertex pairs at distance at most one in the SAT curves](unit-vertex-pairs.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.1, Lemmas 3.1 and 3.3 (distances) and Lemma 3.5 (the traversal).
