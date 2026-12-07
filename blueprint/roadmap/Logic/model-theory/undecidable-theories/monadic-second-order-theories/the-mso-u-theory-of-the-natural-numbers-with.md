# Undecidability of the full MSO+U theory of the natural-number order

**Theorem (Bojańczyk, Parys and Toruńczyk, Theorem 1.1).** Fix the unlabelled structure $(\mathbb N,\le)$. There is no algorithm that halts on every finite [MSO+U](monadic-second-order-logic-with-the-unbounding.md) sentence $\theta$ over $\{\le\}$ and decides whether $(\mathbb N,\le)\models\theta$. The input is a sentence, not a word, a machine run or an encoding of a variable structure. Ordinary set quantification is full; the unbounding quantifier ranges over finite witnesses of arbitrarily large size. The strict order in the paper's title and the non-strict order in its theorem are interdefinable here.

The theorem uses no extra set-theoretic assumption. The earlier result under $V=L$ concerned the complete binary tree; it is not the premise for this reduction on words.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

Start with a two-counter machine with designated initial and final states. The question is whether there exists a **finite** accepting run starting from the initial state with both counters zero; rather than assuming a bound on the counters or the run length, the reduction encodes them in a word.

Lemma 3.2 effectively produces a formula defining a language over $\{1,2,3,4\}$. Its words have infinitely many occurrences of $1$. In the tree sequence encoded by such a word the depth-3 degrees tend to infinity, and all but finitely many depth-1 nodes have a common degree $d$. For each $1\le i\le d$, all but finitely many depth-2 nodes that are $i$th children have a common degree $n_i$. Consecutive pairs in $n_1-1,\ldots,n_d-1$ encode the two counters in successive configurations of an accepting run. Subtracting one matters: a depth-2 node cannot have degree zero. Lemmas 2.1–2.2 and 3.1 let the logic compare the relevant degrees through boundedness, without adding arithmetic to the signature.

The language is nonempty if and only if the machine has an accepting run. Now existentially quantify four unary sets of positions and require that they partition $\mathbb N$. Interpret letter $i$ by the $i$th set in the formula from Lemma 3.2. The resulting *sentence over the bare order* is true exactly when an accepting word exists. Thus a decision procedure for the theory would decide the machine problem.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, Theorem 1.1 (p. 21:1); Lemmas 2.1–2.2 (pp. 21:3–4); Lemma 3.1 (p. 21:4), the machine convention (p. 21:5), and Lemma 3.2 with its reduction (pp. 21:6–7). See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
