# Model checking the global logic on choreographies with recursion is undecidable

**Theorem.** There is no algorithm that takes a finite state $\sigma$, a finite term $C$ of the global calculus with recursion allowed, and a finite formula $\phi$ of the global logic, and always decides whether $C\models_\sigma\phi$. This already holds for a fixed formula: fix a participant $A$ and distinct store variables $str_1,str_2$ at $A$, and take

$$
\Phi=\Diamond\bigl((str_1@A=str_2@A)\land(str_1@A\ne\epsilon)\land(str_2@A\ne\epsilon)\bigr).
$$

Here $x@A$ denotes the variable $x$ located at $A$, $\epsilon$ is the empty binary word, and the word constant in each test is evaluated at $A$. The modality $\Diamond$ asks whether some finite execution reaches a configuration satisfying its argument. The undecidability holds when the store assigns binary words to finitely many located variables, including every variable read by the instance, and the only data operations are equality tests and the attachment of constant binary prefixes and suffixes to words.

**Proof.** Reduce from binary Post correspondence. An instance is a finite list of pairs of binary words, and a solution is a nonempty sequence of pair indices, with repetition allowed, whose two concatenations agree. If the list is empty, replace it by the fixed unsolvable instance $\{(0,00)\}$. If it contains $(\epsilon,\epsilon)$, replace it by the fixed solvable instance $\{(0,0)\}$. Otherwise leave it unchanged. This computable preprocessing preserves solvability and yields a nonempty instance without a pair having two empty sides. Construct its [marked append configuration](pcp-choreography-with-a-marker.md). The [corrected reduction](pcp-encoding-satisfies-the-fixed-formula.md) shows that this configuration satisfies $\Phi$ exactly when the preprocessed instance has a solution. Since the choreography and initial store are computable from the list and $\Phi$ does not depend on it, a decider for this fixed formula would decide binary Post correspondence.

## Depends on

- [The global calculus of choreographies](global-calculus.md)
- [The global logic for choreographies](global-logic-for-choreographies.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [The marked PCP choreography satisfies the fixed formula exactly for solvable instances](pcp-encoding-satisfies-the-fixed-formula.md)

## Remarks

Theorem 4.3 states the undecidability result, but its proof sketch does not justify the reduction for Definition 4.2 as written. The two return communications update the words separately. For the single pair $(0,00)$, the store holds $(0,00)$ after one round and $(00,00)$ after the first return of the second round. Thus the unmodified choreography satisfies $\Phi$, although a sequence of $m\ge1$ copies has concatenation lengths $m$ and $2m$ and is not a solution. The proof above uses a modification of Definition 4.2 that prevents such an intermediate state from witnessing $\Phi$.

Remark 4.4 identifies the shared store as the means by which the parallel components interact. It conjectures decidability after removing variables; that is a different restriction from the recursion-free case treated in Section 5.

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt, and Hugo A. López, "A Logic for Choreographies," *Electronic Proceedings in Theoretical Computer Science* 69 (2011), pp. 29–43, <https://doi.org/10.4204/EPTCS.69.3>; [arXiv version 1](https://arxiv.org/pdf/1110.4159v1), Table 3 and Definition 4.1 (p. 37), Definition 4.2 (pp. 37–38), Theorem 4.3 and Remark 4.4 (p. 38), and Section 5 (pp. 39–42).
