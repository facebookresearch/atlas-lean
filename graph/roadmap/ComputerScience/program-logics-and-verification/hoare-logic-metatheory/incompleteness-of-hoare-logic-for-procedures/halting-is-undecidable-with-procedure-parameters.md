# Halting is undecidable with procedure parameters

For every finite interpretation $I$ whose domain has at least two elements, the halting problem is undecidable for programs of an [Algol-like language](algol-like-programs-with-procedure-parameters.md) with procedures as parameters of calls, recursion, static scope, global variables and internal procedures. This contrasts with flowchart and while schemes, which over a finite domain are finite-state machines and whose halting problem is therefore decidable. The proof simulates a queue machine, with instructions to enqueue the value of a variable, to dequeue into a variable and to branch on an equality: the queue is stored in the local variables of the successive activations of a recursive procedure, and static scope lets a procedure passed as a parameter return control to earlier activations.

## Expansion

- Define a queue machine program as a finite sequence $Q=1{:}\,\mathrm{INST}_1;\dots;K{:}\,\mathrm{INST}_K$ of instructions over variables and one queue, each instruction being *enqueue* $x$ (add the value of $x$ to the rear of the queue), *dequeue* $x$ (remove the front entry from the queue and place it in $x$) or *if* $x=y$ *then go to* $L$ (Clarke, 1979, §3, p. 134).
- Prove that the halting problem for queue machines is undecidable (used without proof in Clarke, 1979, §3, proof of Lemma 3.1, p. 134).
- Prove that for every queue machine program $Q$ whose first instruction is an enqueue there is a program $S_Q$ of the language, which keeps the queue entries in a local variable of the successive activations of a recursive procedure and passes a local procedure as a parameter of each recursive call so that a dequeue reaches the earliest activation, such that for every finite interpretation $I$ with $|I|\ge2$, $S_Q$ halts for the initial values of its global variables if and only if $Q$ runs to the end of its program (stated without proof in Clarke, 1979, §3, proof of Lemma 3.1, pp. 134–135).

## Depends on

- [Algol-like programs with procedure parameters](algol-like-programs-with-procedure-parameters.md)

## Proof depends on

None.

## Sources

- E. M. Clarke, "Programming language constructs for which it is impossible to obtain good Hoare axiom systems", *Journal of the ACM* 26(1):129–147, 1979, <http://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf>, Section 3, Lemma 3.1 and the simulation that follows it.
