# Positive marginal decision problem for a Bayesian network

Decode the whole input bitstring as a pair $(N,(i,x))$. The list $N$ describes a Bayesian
network on binary variables, $i$ is a natural number indexing the query node $X$, and $x$ is
a Boolean. Throughout, the Boolean false stands for value $0$ and true for value $1$.
If $N$ has length $n$, require $i<n$, so the network cannot be empty.

- List the nodes in topological order, numbered from $0$. Node $k$ is a pair $(U,T)$.
  The list $U$ gives its parents as distinct natural numbers less than $k$. These lists
  specify all edges, directed from parent to child.
- The conditional probability table $T$ is a list of rows $(u,\theta)$, in any order.
  Each $u$ is a list of $|U|$ natural numbers in $\{0,1\}$ giving the parent values in the order
  of $U$. Every such assignment occurs exactly once. A root has one row with $u$ empty.
- The list $\theta$ contains two pairs of natural numbers $(a,b)$, first for value $0$ and
  then for value $1$. Each represents the probability $a/b$, with $b>0$ and $a\le b$.
  The two probabilities must sum to one. The fractions need not be in lowest terms.

Use the following bitstring encoding recursively:

- A Boolean occupies exactly one bit, $0$ for false and $1$ for true. A natural number has
  its binary digits least significant first, with no trailing zero; zero has empty code.
  The natural-number decoder is total: on a nonempty string ending in $0$ it reads an
  implicit final $1$ after the last bit.
- A block encodes a bitstring by replacing each bit $b$ with $1b$ and appending a single
  $0$. To parse a block, read a bit: $0$ ends the block, while $1$ requires a following
  payload bit and then another parsing step.
- A pair starts with a block containing the first component's code; the entire remainder
  encodes the second component. A list concatenates one block per element in order, with
  no length field. Parse blocks until the list input is exhausted.

Reject any failed parse or malformed instance. Otherwise accept exactly when $P(X=x)>0$.
Here $P$ is the joint law of the network and $P(X=x)$ sums the probabilities of all full
assignments that give $X$ the value $x$. There is no evidence to condition on.

## Depends on

- [Bayesian network](../bayesian-networks/bayes-net.md)
- [Joint distribution of a Bayesian network](../bayesian-networks/joint-2.md)
- [Marginal on a finite set of nodes as a filtered sum](../bayesian-networks/marginal-coe.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Node](../../../../TheoryOfComputation/np-completeness/satisfiability/most-probable-explanation-in-bayesian-networks/node.md)
- [Is Node](../../../../TheoryOfComputation/np-completeness/satisfiability/most-probable-explanation-in-bayesian-networks/is-node.md)
- [Is Distribution](../../../../TheoryOfComputation/np-completeness/satisfiability/most-probable-explanation-in-bayesian-networks/is-distribution.md)
- [Bitstring encodings](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md)
- [Encoding function of a bitstring encoding](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-encode.md)
- [Decoding function of a bitstring encoding](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode.md)
- [Self-delimiting form of a bitstring](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/delimit.md)
- [Parsing one self-delimiting block](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/undelimit.md)
- [Parsing a list of booleans into self-delimiting blocks](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/undelimit-blocks.md)
- [Normalization of a raw binary natural-number payload](../../../../TheoryOfComputation/np-completeness/cook-levin/conversions-between-bit-string-encodings/normalizing-the-total-binary-natural-number-deco/normalize-nat.md)

## Related topics

- [Payload normalization agrees with decode-then-encode](../../../../TheoryOfComputation/np-completeness/cook-levin/conversions-between-bit-string-encodings/normalizing-the-total-binary-natural-number-deco/normalize-nat-eq-encode-decode.md)
- [BN positivity (Cooper's PIBNETD)](../../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/bn-pos-dec.md)

## Sources

- For the node list, `Node`, `IsNode` and `IsDistribution` in `library/CSLibExt/Complexity/NPComplete/MostProbableExplanationDefs.lean`, with domain size two. Only the node format is used here, not the evidence and threshold of the explanation problem.
- For the bitstring of the node list paired with the query, the Boolean, product and list instances of `BitstringEncoding` in `library/MathlibExt/Computability/Complexity.lean` and the natural-number instance in `library/MathlibExt/Computability/BinaryNatEncoding.lean`. For decoding arbitrary natural-number payloads, see `normalizeNat_eq_encode_decode` in `library/CSLibExt/Computability/Complexity/FramedCNF/Normalize.lean`.
- F. G. Cozman and D. D. Mauá, [*Bayesian Networks Specified Using Propositional and Relational Constructs: Combined, Data, and Domain Complexity*](https://cdn.aaai.org/ojs/9680/9680-13-13208-1-2-20201228.pdf), AAAI 2015, p. 3519, Basic Concepts: the graph and explicit rational tables.
- D. D. Mauá, C. P. de Campos, A. Benavoli and A. Antonucci, [*Probabilistic Inference in Credal Networks: New Complexity Results*](https://www.jair.org/index.php/jair/article/download/10893/25979), Journal of Artificial Intelligence Research 50 (2014), §3.3, p. 616: the binary representation of a rational number.
- J. Wang, J. Byrnes, M. Valtorta and M. Huhns, [*On the combination of logical and probabilistic models for information analysis*](https://cse.sc.edu/~mgv/papers/wangValtortaAPIN.pdf), Applied Intelligence 36 (2012), §3.1, PIBNETD: the query with a specified value.
