# Secure pseudorandom functions rule out efficient PAC learning of circuits

For each positive input length $n$, let $C_n[s(n)]$ be the functions represented by circuits from a fixed typical class $C$ with at most $s(n)$ wires, where $s$ is a fixed polynomial size bound. Suppose there is a family of functions $F_k:\{0,1\}^n\to\{0,1\}$, indexed by keys $k\in\{0,1\}^n$, with all $F_k$ in $C_n[s(n)]$ and with the following properties:

- One deterministic algorithm computes $F_k(x)$ from $k$ and $x$ in time polynomial in $n$.
- For every probabilistic polynomial-time oracle algorithm $D$, the following advantage is negligible in $n$:

    $$
    \left|\Pr_{k,D}[D^{F_k}(1^n)=1]-\Pr_{G,D}[D^G(1^n)=1]\right|.
    $$

Here the key is uniform and secret, $G$ is uniform over all Boolean functions on $n$ bits, and each oracle is fixed for the entire run, independently of the coins of $D$. The algorithm may query any $n$-bit input adaptively. Negligible means eventually smaller than $1/Q(n)$ for every positive polynomial $Q$.

Then $C[s]$ has no polynomial-time weak learner under the uniform distribution with membership queries. In particular, no efficient PAC learner can handle all of $C[s]$, even for that one distribution and with those queries. This includes general Boolean circuits with any fixed polynomial wire bound that accommodates the family.

Here the PAC requirement is to succeed on every target and for every $0<\varepsilon,\delta<1$. With probability at least $1-\delta$, the hypothesis must have uniform error at most $\varepsilon$. Training and evaluation on a new input must both take time polynomial in $n$, $s(n)$, $1/\varepsilon$ and $1/\delta$. The learner may be improper: it may output a binary description in any hypothesis class with a fixed polynomial-time evaluator that does not query the target.

## Depends on

- [Circuit classes with a wire bound for learning](wire-bounded-circuit-classes.md)
- [Weak learning of circuits with membership queries under the uniform distribution](weak-learning-with-membership-queries.md)
- [Efficient PAC learning of representation classes](efficient-pac-learning-of-representation-classes.md)
- [Learning from uniform random examples](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/learning-from-uniform-random-examples.md)
- [Polynomial-time computable functions](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Real world of the PRF experiment](../../../cryptography/symmetric-key/pseudorandom-functions/prf-real.md)
- [Random world of the PRF experiment](../../../cryptography/symmetric-key/pseudorandom-functions/prf-rand.md)
- [PRF advantage](../../../cryptography/symmetric-key/pseudorandom-functions/prf-advantage.md)
- [Asymptotic PRF security relative to a class of distinguishers](../../../cryptography/symmetric-key/pseudorandom-functions/prfsecure.md)
- [Distinguishing advantage](../../../cryptography/security-games/games-and-advantages/advantage.md)
- [Negligible advantage](../../../cryptography/security-games/asymptotic-security/negligible-adv.md)
- [Efficient adversaries](../../../cryptography/security-games/asymptotic-security/efficient-adversaries.md)
- [Probabilistic polynomial-time Turing machines](../../../cryptography/security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Adaptive oracle algorithms](../../../cryptography/security-games/oracle-algorithms/oracle-comp.md)

## Proof depends on

- [Weak learners give complexity distinguishers](weak-learners-give-complexity-distinguishers.md)
- [Complexity distinguisher for a circuit class](complexity-distinguisher.md)
- [Averaging a pointwise bound](../../../cryptography/security-games/games-and-advantages/win-prob-bind-le.md)
- [Negligible advantages fall below every inverse polynomial](../../../cryptography/security-games/asymptotic-security/eventually-le.md)
- [Logspace-uniform Boolean circuits characterize textbook polynomial time](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-uniform-circuits-characterize-p.md)

## Sources

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §1.1, p. 18:4 (incompatibility of learning and pseudorandomness), §2.2, Definition 7, pp. 18:15–16 (learner), and §3.1, Lemma 22 and proof, p. 18:19 (uniform oracle reduction).
- S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7, December 2012 version, §7.2, pp. 223–224 (hardness of prediction even with membership queries).
- A. Elbaz, H. K. Lee, R. A. Servedio and A. Wan, [*Separating Models of Learning from Correlated and Uncorrelated Data*](https://www.cs.columbia.edu/~atw12/papers/elsw07.pdf), Journal of Machine Learning Research 8, 2007, §2.1, Definition 2, pp. 279–280 (uniform PAC guarantee), and §2.2, Definition 5, p. 281 (Boolean family, key, evaluation and security experiment).
- M. Kearns and L. Valiant, [*Cryptographic Limitations on Learning Boolean Formulae and Finite Automata*](https://www.cis.upenn.edu/~mkearns/papers/cryptojacm.pdf), Journal of the ACM 41(1), 1994, §2.1.1–2.1.3, pp. 70–71 (representations and conversion of polynomial-time evaluators to circuits), §2.2.2, p. 73 (unrestricted hypothesis class), and §2.3, p. 74 (circuit targets).
- S. Shalev-Shwartz and S. Ben-David, [*Understanding Machine Learning: From Theory to Algorithms*](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf), Cambridge University Press, 2014, authors’ copy, §8.1, p. 102 (cost of prediction), and §8.4, pp. 108–110 (background on trapdoor inverses, not the membership-query reduction).
- L. G. Valiant, [*A Theory of the Learnable*](https://doi.org/10.1145/1968.1972), Communications of the ACM 27(11), 1984, pp. 1134–1142, closing discussion of chosen-plaintext security and learning (not read; unverified).
