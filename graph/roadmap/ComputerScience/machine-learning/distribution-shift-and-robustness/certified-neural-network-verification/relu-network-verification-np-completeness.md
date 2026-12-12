# NP-completeness of exact verification for ReLU neural networks

Deciding whether a rational feedforward ReLU neural network admits an input satisfying a system of linear input and output inequalities is NP-complete.

Consider the **ReLU-Verification** decision problem: given a feedforward ReLU neural network $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ with rational weights and biases, together with rational linear input constraints $A_{\mathrm{in}} x \le b_{\mathrm{in}}$ and linear output constraints $A_{\mathrm{out}} f(x) \le b_{\mathrm{out}}$, decide whether there exists $x \in \mathbb{R}^{d_0}$ satisfying both systems.

Then **ReLU-Verification is NP-complete** (Katz et al., CAV 2017, Theorem 1 and Appendix I).

**Proof outline.** Membership in NP follows by guessing the active/inactive sign pattern $s \in \{0, 1\}^N$ of all $N$ ReLU neurons; fixing $s$ reduces every ReLU constraint to linear inequalities and equations, yielding a polynomial-size rational linear program solvable in polynomial time. NP-hardness follows by a polynomial-time reduction from 3-SAT: continuous inputs $x_i \in [0, 1]$ are forced into $\{0, 1\}$ by the two-neuron ReLU gadget $g(t) = \operatorname{ReLU}(2t - 1) + \operatorname{ReLU}(1 - 2t) = |2t - 1|$ constrained to $g(x_i) \ge 1$ (attained on $[0, 1]$ iff $x_i \in \{0, 1\}$), and each 3-CNF clause is encoded by a ReLU disjunction threshold gadget.

## Depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Proof depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Sources

- G. Katz, C. Barrett, D. L. Dill, K. Julian, and M. J. Kochenderfer, *Reluplex: an efficient SMT solver for verifying deep neural networks*, Computer Aided Verification (CAV 2017), Lecture Notes in Computer Science 10426, Springer, 2017, 97–117, Appendix I (Theorem 1). <https://doi.org/10.1007/978-3-319-63387-9_5>
