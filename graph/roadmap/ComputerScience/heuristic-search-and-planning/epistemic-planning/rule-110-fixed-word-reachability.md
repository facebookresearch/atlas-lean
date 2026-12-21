# Fixed-word reachability for rule 110 is undecidable

The input consists of binary words $\alpha,\beta,\gamma$, with $\alpha$ and $\gamma$ nonempty. Either period may have length one, and $\beta$ may be empty. Form the configuration $c_0=\alpha^\omega\beta\gamma^\omega$ on $\mathbb Z$: place $\beta$ at positions $0,\ldots,|\beta|-1$, repeat copies of $\alpha$ ending just before position $0$, and start the copies of $\gamma$ at $|\beta|$. Read each copy from left to right.

Let $c_{t+1}(i)=f_{110}(c_t(i-1),c_t(i),c_t(i+1))$ for every integer $i$, using the elementary cellular automaton of Wolfram number $110$. Fix $h=01101001101000$, indexed from $0$.

**Theorem.** No algorithm decides, from the three words, whether

$$
\exists t\ge 0,\ \exists i\in\mathbb Z,\ \forall j\in\{0,\ldots,13\},\quad c_t(i+j)=h_j,
$$

where $t$ is an integer. An occurrence in the initial configuration counts. The word $h$ is not an input.

The origin and binary coding are conventions here. Concatenate $1^{|u|}0u$ for $u=\alpha,\beta,\gamma$ in that order and prepend a $1$ as the most significant bit of a natural number. Undecidability means that no computable predicate on natural numbers agrees with the answer on all such codes with nonempty outer words.

## Depends on

- [Elementary cellular automata and Wolfram numbers](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/elementary-cellular-automata-and-wolfram-numbers.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The missing proof prerequisite is Cook's compiler as a statement: a computable map from a single-tape Turing machine and its input to words $\alpha,\beta,\gamma$ with $\alpha,\gamma$ nonempty such that rule 110, started from $\alpha^\omega\beta\gamma^\omega$, produces the fourteen bits $h$ if and only if the machine halts. Cook (2009) gives this compiler in §1 and states the equivalence there (p. 31). He also explains why a computation that never halts never shows $h$: the block first appears in the collision that creates the glider $F$. This covers every row, including the initial row, the periodic tails and their boundaries. A good expansion states the compiler and proves both directions. Cook's 2004 §4.6 asks about production of the glider $F$, not this particular block, and the IJCAI paper states the fixed-word theorem by attribution.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.1, Example 1 and Definition 6 (p. 4782), and §4.1, Theorem 3 and the preceding paragraph (p. 4784), for the rule, the word and the undecidability statement. The bounds here are those of Theorem 3, not the strict bounds in the opening of §4.1. Theorem 3 refers to Cook (2009), listed below, and the preceding paragraph to Urban Larsson, *Impartial games emulating one-dimensional cellular automata and undecidability*, *Journal of Combinatorial Theory, Series A* 120(5), 2013, Theorem 5.1 (not read; unverified).
- Matthew Cook, [A Concrete View of Rule 110 Computation](https://doi.org/10.4204/EPTCS.1.4), *The Complexity of Simple Programs 2008*, EPTCS 1, 2009, pp. 31–55, read as arXiv:0906.3248v1: the abstract and §1 (p. 31), for an initial row that is periodic to the left and to the right of a finite middle word, and for the production of $h$ exactly when the compiled Turing machine halts.
- Matthew Cook, [Universality in Elementary Cellular Automata](https://content.wolfram.com/sites/13/2023/02/15-1-1.pdf), *Complex Systems* 15(1), 2004, §1 (p. 1) for the local rule and §4.6 (p. 37) for the glider question.
