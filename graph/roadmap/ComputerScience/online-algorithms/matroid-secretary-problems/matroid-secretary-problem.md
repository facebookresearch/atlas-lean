# Matroid secretary problem

An instance of the *matroid secretary problem* on a finite set $E$ consists of a matroid $M$ whose ground set is all of $E$ (a nonempty family of *independent* subsets of $E$, closed under subsets and satisfying the exchange axiom) and a weight function $w : E \to \mathbb{R}_{\ge 0}$.

- The elements of $E$ arrive in an order drawn uniformly at random from all $|E|!$ orders.
- On each arrival the algorithm sees the element and its weight, and irrevocably accepts or rejects it. Its decision may depend only on the elements and weights seen so far, and the accepted set must stay independent after every arrival.
- The objective is the expected total weight of the accepted set, over the random order. It is compared with the offline optimum $\mathrm{OPT} = \max\{\sum_{e \in I} w(e) : I \text{ independent}\}$, the maximum total weight of an independent set.

An instance does not require *well-behaved* weights, those in which distinct elements tie only at weight $0$. The set $E$ may be empty: then the only order and the accepted set are empty, and both the expected weight and the optimum are $0$. The source's ground set is nonempty.

## Remarks

The source's claims beyond the statement above. Babaioff, Immorlica and Kleinberg call an algorithm "c-competitive or a c-approximation" if "the expected weight of the selected set (over a uniform random ordering of elements) is always within a c factor of the weight of the maximum weight basis for any assignment of weights to the ground set" (§2). They assume well-behaved inputs, calling the assumption "essentially without loss of generality, because any algorithm which achieves competitive ratio c on well-behaved inputs can be easily transformed into an algorithm which is (1 + ε)c-competitive on all inputs (the proof is deferred to the journal version)" (§2). They "design an O(log k)-competitive algorithm for general matroids (where k is the rank of the matroid), and give constant-competitive algorithms for several special cases including graphic matroids, transversal matroids of bounded left degree, and their truncations", and "leave open the question of whether there is a constant-competitive secretary algorithm for general matroids" (§1).

## Sources

- Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, "Matroids, Secretary Problems, and Online Mechanisms", *Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms (SODA)*, 2007, pp. 434–443, <https://courses.cs.duke.edu/cps296.3/spring07/matroidSecretaries.pdf>: §1 (the results and the open question), §2 (the model, the competitive ratio, the classical secretary problem as the rank-one uniform matroid, and well-behaved inputs).
