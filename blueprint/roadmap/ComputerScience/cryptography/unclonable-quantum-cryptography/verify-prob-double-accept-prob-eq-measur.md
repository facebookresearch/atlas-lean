# Verification and double acceptance in Wiesner's quantum money as measurements

Let the
bank hold a ledger `bank` (a partial map from serial numbers to pairs of $n$-bit strings) with an
unused serial number $\mathsf{id}$, and let it choose secret strings $x, \theta \in \{0,1\}^n$,
record $(\mathsf{id}, x, \theta)$ and issue the banknote
$|x\rangle_\theta = \bigotimes_{i=1}^n H^{\theta_i}|x_i\rangle$ (`issue`; the strings are sampled
uniformly, and the statement holds for each sampled pair). Then:

* there is a measurement `Λ` of the $n$ qubits with outcomes $y \in \{0,1\}^n$ whose effect for
  $y$ is the product over $i$ of the projectors onto $H^{\theta_i}|y_i\rangle$, that is, the
  measurement of each qubit $i$ in the basis $\theta_i$, and for every state $\rho$ the bank's
  verification at $\mathsf{id}$ accepts $\rho$ with the probability that `Λ` gives the outcome
  $x$;
* there is a measurement `Λ₂` of two $n$-qubit registers with outcomes $(y, y')$ whose effect is
  the tensor product of the effects of `Λ` for $y$ and for $y'$, that is, both registers are
  measured qubit by qubit in the bases $\theta_i$, and for every counterfeiting attack, a
  quantum channel `A` sending one banknote to a state on two registers, the attack succeeds
  (`doubleAcceptProb`) with the probability that `Λ₂` gives the outcome $(x, x)$ on the output
  of `A` on the banknote: both registers pass verification.

## Sources

- S. Wiesner, "Conjugate coding", ACM SIGACT News 15(1) (1983), 78–88; A. Molina, T. Vidick and J. Watrous, "Optimal counterfeiting attacks and generalizations for Wiesner's quantum money", TQC 2012, LNCS 7582 (2013), 45–64, §3, arXiv:1202.4010.
