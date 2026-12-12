# Matroid secretary problem

An instance of the *matroid secretary problem* on a finite set $E$ consists of a matroid $M$ whose ground set is all of $E$ (a nonempty family of *independent* subsets of $E$, closed under subsets and satisfying the exchange axiom) and a weight function $w : E \to \mathbb{R}_{\ge 0}$.

- The elements of $E$ arrive in an order drawn uniformly at random from all $|E|!$ orders.
- On each arrival the algorithm sees the element and its weight, and irrevocably accepts or rejects it. Its decision may depend only on the elements and weights seen so far, and the accepted set must stay independent after every arrival.
- The objective is the expected total weight of the accepted set, over the random order. It is compared with the offline optimum $\mathrm{OPT} = \max\{\sum_{e \in I} w(e) : I \text{ independent}\}$, the maximum total weight of an independent set.

An instance does not require *well-behaved* weights, those in which distinct elements tie only at weight $0$. The set $E$ may be empty: then the only order and the accepted set are empty, and both the expected weight and the optimum are $0$. The source's ground set is nonempty.

## Remarks

Babaioff, Immorlica and Kleinberg (§§1–2) discuss competitiveness, the treatment of ties and bounds for general and special matroids.

## Sources

- Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, "Matroids, Secretary Problems, and Online Mechanisms", *Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms (SODA)*, 2007, pp. 434–443, <https://courses.cs.duke.edu/cps296.3/spring07/matroidSecretaries.pdf>: §1 (the results and the open question), §2 (the model, the competitive ratio, the classical secretary problem as the rank-one uniform matroid, and well-behaved inputs).
