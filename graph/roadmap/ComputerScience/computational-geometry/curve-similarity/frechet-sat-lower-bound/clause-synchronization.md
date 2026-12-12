# Following the same clause through a continuous traversal

This part of Bringmann's reduction concerns a continuous traversal of width at most $1.001$ through the two curves that list the partial assignments of a CNF formula. Its object is the pair of assignment gadgets selected by the traversal, not an arbitrary pair of gadgets.

## Expansion

Separate the geometric steps in the proof of Lemma 3.7:

- Locate the first gadget using the visit to $s_2^*$, and the second using the subsequent visit to $r_1$ in that first gadget.
- For each clause $i$, take the first time at which either walker reaches its $i$-th clause vertex in the selected gadgets. Isolate the induction in Claim 3.8: at that time each walker is within distance $1/9$ **along its curve** of its corresponding clause vertex.
- Isolate the final point-to-segment estimate for a clause false on both halves. It is a bound on Euclidean separation, rather than on distance along either curve.

## Depends on

- [The two curves encoding a CNF formula](split-assignment-curves.md)
- [Continuous Fréchet traversals with pauses](continuous-traversals.md)

## Proof depends on

- [Close points on two assignment gadgets](close-gadget-points.md)

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.2, proof of Lemma 3.7, especially Claim 3.8 and the final distance estimate.
