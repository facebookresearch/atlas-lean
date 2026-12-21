# Asynchronous session subtyping without covariance and contravariance is undecidable

Asynchronous session subtyping remains undecidable when outputs of the subtype must be matched by outputs with exactly the same labels and inputs likewise, so that only output anticipation distinguishes it from type equality.

Let $\le$ now denote the asynchronous subtyping of Bravetti, Carbone and Zavattaro (Theoretical Computer Science 722, 2018, Definition 2.4): the relation of [asynchronous subtyping](asynchronous-subtyping-of-binary-session-types.md) with one more condition in clause 2, namely that if $\mathcal{A} \ne [\,]^1$ then every continuation $T_i$ ($i \in I$) contains at least one input branching (no orphan messages). The relation $\le_{\mathsf{tout}}$ adds the requirement $I = J_k$ in clause 2 (no output covariance), $\le_{\mathsf{tin}}$ adds $I = J$ in clause 3 (no input contravariance), and $\le_{\mathsf{tin,tout}}$ adds both. As in the source, session types here are closed (every recursion variable lies under a binder $\mu \mathbf{t}$) with guarded recursion (in $\mu \mathbf{t}.T$, the variable $\mathbf{t}$ occurs only under an output or input), and an instance is a pair of such finite type terms over a finite set of labels.

**Theorem.** Each of the relations $\le_{\mathsf{tin,tout}}$, $\le_{\mathsf{tin}}$ and $\le_{\mathsf{tout}}$ on session types is undecidable: no algorithm decides, given $T$ and $S$, whether $T$ is related to $S$.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Single-consuming queue machine](single-consuming-queue-machine.md)
- [Finite-control encoding for a single-consuming queue machine](single-consuming-finite-control-encoding.md)
- [Queue-content encoding for a single-consuming queue machine](single-consuming-queue-encoding.md)

## Expansion

The reduction starts from [single-consuming queue machines](single-consuming-queue-machine.md) (Definition 4.7) and uses the [finite-control encoding](single-consuming-finite-control-encoding.md) and [queue-content encoding](single-consuming-queue-encoding.md) (Definition 4.9 and Figure 4).

The remaining reduction steps are the undecidability of termination for single-consuming queue machines (Theorem 4.8, by reduction from ordinary queue machines in Appendix C.2) and the proof that $F_{\varnothing}(s)\le_{\mathsf{tin,tout}}G(x\#)$ holds exactly when the machine does not terminate on $x$ (Theorem 4.11). The argument leading to Corollaries 4.12 and 4.13 also needs the fact that on these encoded pairs the same equivalence holds for $\le_{\mathsf{tin}}$, $\le_{\mathsf{tout}}$, and $\le$: allowing label-set inclusions does not change which encoded pairs are related.

The accompanying boundary results are dual closure of $\le_{\mathsf{tin,tout}}$ (Proposition 2.9), decidability without input contravariance when every output selection in both types has exactly one label (Corollary 3.14), and decidability without output covariance when every input branching in both types has exactly one label (Corollary 3.17).

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between decidability and undecidability of asynchronous session subtyping", *Theoretical Computer Science* 722, 19–51, 2018, <https://doi.org/10.1016/j.tcs.2018.02.010>; read as arXiv:1703.00659v3, <https://arxiv.org/abs/1703.00659v3>: Definitions 2.4 and 2.8 (restrictions $\mathsf{tin}$ and $\mathsf{tout}$), Definition 4.7, Theorems 4.8 and 4.11, Corollaries 4.12 and 4.13 of that version.
