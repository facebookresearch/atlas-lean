# Complete fairness in secure two-party computation

Gordon, Hazay, Katz and Lindell showed that, despite Cleve's impossibility, some non-trivial Boolean functions such as the millionaires' problem can be computed with complete fairness against malicious adversaries.

**Theorem (Gordon–Hazay–Katz–Lindell, 2011).** Assume oblivious transfer secure against malicious adversaries exists. (a) Every two-party Boolean function $f : X \times Y \to \{0,1\}$ on polynomial-size domains whose matrix contains no embedded XOR (no $x_1, x_2, y_1, y_2$ with $f(x_1, y_1) = f(x_2, y_2) \ne f(x_1, y_2) = f(x_2, y_1)$), such as the greater-than function for the millionaires' problem and the OR function, can be computed with complete fairness: there is a protocol such that every efficient malicious adversary corrupting one party can be simulated in an ideal model in which both parties always receive the output. (b) There are also functions with embedded XORs that can be computed with complete fairness, using a protocol with a super-logarithmic number of rounds, provided certain linear-algebraic conditions on the function hold.

## Expansion

The protocols first run a secure-with-abort phase that prepares sequences of backup outputs; in the protocol for (a), the parties then learn outputs gradually in an order fixed by the inputs, so that an aborting party learns the true output only in a round where its abort reveals nothing beyond it. For (b), a randomly chosen special round, before which backup values are computed on random inputs, together with a careful choice of output distributions, makes the ideal-world simulator able to match any abort strategy.

Key unstated prerequisites needed before this node is ready for formalization:

- Complete fairness and simulation in the ideal model.
- Security with abort and gradual release of outputs.
- Cleve's impossibility result for coin tossing.

## Depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Proof depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)
- [Security of Yao's garbled-circuit protocol against semi-honest adversaries](../security-of-yao-s-garbled-circuit-protocol.md)

## Sources

- S. D. Gordon, C. Hazay, J. Katz and Y. Lindell, "Complete Fairness in Secure Two-Party Computation", J. ACM 58(6) (2011), 1–37, [https://doi.org/10.1145/2049697.2049698](https://doi.org/10.1145/2049697.2049698) (main theorems on completely fair protocols).
