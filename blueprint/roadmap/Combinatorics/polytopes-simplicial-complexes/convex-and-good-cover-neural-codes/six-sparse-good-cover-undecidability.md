# Good-cover recognition is undecidable for 6-sparse codes

No algorithm can take the number $n$ of neurons and a list of codewords $\mathcal C\subseteq 2^{[n]}$, each of size at most six, and always decide whether $\mathcal C$ has a good-cover realization. Equivalently, local goodness is undecidable on this class. The bound limits the size of each word, not the total number of neurons.

## Proof sketch

Start with a finite four-dimensional simplicial complex $\Delta$. List each face as a codeword and, for each nonempty face, also list that face with a fresh neuron $v$ adjoined. These are exactly the words of the cone code with the singleton $\{v\}$ omitted. Each face of $\Delta$ has at most five vertices, so each output word has at most six. The cone code has a good-cover realization exactly when $|\Delta|$ is contractible. A decision algorithm for the codes would therefore decide contractibility in dimension four.

## Remarks

Theorem 4.3 of [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2) prints “5-sparse.” Under Definition 4.1, a four-dimensional face has five vertices and its cone word has six. That word is not the deleted singleton: the proof gives the six-sparse bound stated here, not a five-sparse bound.

For [3-sparse codes](three-sparse-good-cover-decidability.md), Proposition 4.4 gives a decision algorithm. In the same version, §4.1 leaves the four-sparse good-cover problem open. Question 4.5 asks a different question: whether convexity of an unrestricted code is decidable.

## Depends on

- [Neural codes and their realizations](neural-codes-and-their-realizations.md)
- [Sparse neural codes](sparse-neural-codes.md)
- [Convex and good-cover neural codes](convex-and-good-cover-codes.md)
- [Locally good neural codes](locally-good-codes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Contractibility is undecidable in dimension four](contractibility-in-dimension-four.md)
- [The cone code with its apex word omitted](cone-code.md)
- [Good covers of cone codes detect contractibility](good-covers-of-cone-codes.md)
- [Local goodness is equivalent to having a good cover](local-goodness-iff-good-cover.md)

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. In [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), see Definition 2.6 (face dimension), Definition 4.1 (sparsity), Lemma 4.2 and the proof of Theorem 4.3 (reduction); compare §4.1, Proposition 4.4 and §4.2, Question 4.5.
