# Wiesner's private-key quantum money

In *Wiesner's quantum money* scheme with $n \ge 0$ qubits, a banknote for secret strings $x, \theta \in \{0,1\}^n$ is the product state $|x\rangle_\theta = \bigotimes_{i=1}^{n} H^{\theta_i}|x_i\rangle$ of BB84 states, where $H^0 = I$ and $H^1$ is the Hadamard gate (for $n = 0$, the unique state of the one-dimensional empty register). The bank keeps a ledger, a partial map from serial numbers to pairs $(x, \theta)$ of $n$-bit strings. To issue a banknote under a serial number $\mathsf{id}$ not yet in the ledger, the bank draws $x$ and $\theta$ independently and uniformly from $\{0,1\}^n$, records $(x, \theta)$ at $\mathsf{id}$ (leaving every other entry of the ledger unchanged), and issues the state $|x\rangle_\theta$ under $\mathsf{id}$; the result is the random pair of the updated ledger and the issued state.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- Verification of a presented state $\rho$ under $\mathsf{id}$ accepts with probability $\operatorname{Tr}(P\rho)$, where $P$ is the projector onto $|x\rangle_\theta$ for the pair $(x, \theta)$ recorded at $\mathsf{id}$, and rejects if $\mathsf{id}$ is not in the ledger ([Wiesner verification probability](verify-prob.md)).
- A counterfeiting attack is a quantum channel $A$ (completely positive and trace preserving) from one banknote register to two; it succeeds with probability $\operatorname{Tr}\bigl((P \otimes P)\,A(P)\bigr)$, both registers being scored against the same recorded pair ([Wiesner two-register acceptance probability](double-accept-prob.md)).
- Verification is the measurement of each qubit $i$ in the basis $\theta_i$, accepting when the outcome is $x$, and a counterfeiting attack succeeds exactly when both output registers pass that measurement ([verification and double acceptance as measurements](verify-prob-double-accept-prob-eq-measur.md)).

## Sources

- Stephen Wiesner, "Conjugate Coding", ACM SIGACT News 15(1) (1983), 78–88.
- Abel Molina, Thomas Vidick, John Watrous, "Optimal Counterfeiting Attacks and Generalizations for Wiesner's Quantum Money", TQC 2012, LNCS 7582 (2013), 45–64, §§3, 3.2 and 3.4, arXiv:1202.4010.
