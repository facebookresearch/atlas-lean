# Encoding the circuit process

The circuit reduction starts with a topologically ordered list of $k\ge1$ assigned inputs and binary AND and OR gates. Its output is an explicitly tabulated decision process, with the last gate as its initial state and zero as its threshold. In the finite-horizon version the paper uses times $0,\ldots,k$; in the discounted version the same circuit test uses a positive discount less than one.

To expand this encoding step, specify the input and output bit formats and the log-space transducer for the reduction. Account for the transition and reward tables, the start state, and the unary horizon or the chosen rational discount. Keep construction of the encoded instance separate from correctness of its value test.

## Depends on

- [The circuit MDP](../pt-mdp.md)
- [Its start state](../pt-start.md)
- [Log-space computability](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

None.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), pp. 443–445 (§2 defines logarithmic-space reduction and the circuit format; proof of Theorem 1 gives the output process).
- M. L. Littman, T. L. Dean and L. P. Kaelbling, [*On the Complexity of Solving Markov Decision Problems*](https://arxiv.org/pdf/1302.4971), UAI 1995, §2 and footnote 1 in §3 (tables of rational numbers and bit size of the discount).
