# Reachability under the promising semantics PS 2.0 is undecidable

For finite-state concurrent programs running under the promising semantics PS 2.0 of C/C++ concurrency, it is undecidable whether given instruction labels of all processes can be reached together, already when every memory access is relaxed. Bounding the number of outstanding promises makes the relaxed fragment decidable.

**Setting (Abdulla, Atig, Godbole, Krishna and Vafeiadis).** A program has finitely many shared memory locations, finitely many processes, and for each process finitely many registers and a finite sequence of labeled instructions: reads $r = x^o$, writes $x^o = r$, read-modify-write operations, fences, assignments of expressions to registers, conditional jumps and assumptions, with access modes $o \in \{\mathsf{rlx}, \mathsf{ra}\}$ (relaxed, release/acquire). Over a *finite data domain*, registers and locations take values in a fixed finite set. PS 2.0 executes such programs on a timestamped message memory: each process keeps views of the memory, may read any message not older than its view, and may *promise* to write a message in the future and *reserve* timestamp intervals. A machine state is *consistent* if every process can fulfill all its outstanding promises running alone from the capped memory. A run is a sequence $MS_0 \to^\ast_{p_{i_1}} MS_1 \to^\ast_{p_{i_2}} \cdots \to^\ast_{p_{i_n}} MS_n$ of blocks of steps, each block by one process, starting from the initial machine state $MS_0$, in which the machine states $MS_1, \dots, MS_n$ after each block are consistent (Section 2.3); the states inside a block need not be. The *reachability problem* asks, given a map $J$ from processes to instruction labels, whether some machine state in which every process $p$ is at label $J(p)$ is reachable by a run. The relaxed fragment uses only $\mathsf{rlx}$ accesses.

**Theorem (Abdulla, Atig, Godbole, Krishna and Vafeiadis).** The reachability problem for concurrent programs over a finite data domain is undecidable under PS 2.0. It remains undecidable for the fragment with only relaxed memory accesses.

The proof also works when executions are restricted to $3$ context switches. Reachability with only release/acquire accesses was already known to be undecidable even without promises (Abdulla, Arora, Atig and Krishna, PLDI 2019). For the relaxed fragment with a bounded number of promises, reachability is decidable, though non-primitive recursive.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Generation branch of the PS 2.0 PCP program](ps2-pcp-generation-branch.md)
- [Separator checks make relaxed reads select a subsequence](ps2-separated-reads-form-subsequence.md)
- [Reciprocal subsequences recover a PCP solution](ps2-reciprocal-subsequences-pcp.md)

## Expansion

The generation branch specifies the first process's writes in Figure 5. The complete program still requires the two-process setup with six shared locations, two local registers, and zero initialization, together with the two marked targets and the remaining code. In particular, specify how the relay process sets the termination flag, reads indices and checks the corresponding $u_i$ on $x$, and copies the indices and letters to $\mathit{index}'$ and $y$ before enabling validation. Specify how the validating process reads those indices, checks the corresponding $v_i$ on $y$, and writes the values back to $\mathit{index}$ and $x$. The separator writes at the ends of the relay and validation word blocks must be reconciled with the displayed reads that check for a separator after the last letter.

For the execution argument, show how the first process can post and certify an arbitrarily long finite stream of index and letter promises in generation mode without fulfilling them in the actual execution. Then derive both subsequence inclusions for each of the index and letter streams from the relay and validation steps and the obligations to fulfill the promises. The separator lemma prevents rereading a letter or index message but does not prevent skipping it; the reciprocal inclusions are needed to rule out skips in executions reaching the marked targets. Prove that validation discharges the promises exactly for matching concatenations on the common nonempty index sequence. Finally, establish both directions of the reachability equivalence: a PCP solution yields a consistent execution reaching both targets, and any consistent execution reaching both targets yields a PCP solution.

## Sources

- Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna and Viktor Vafeiadis, "The Decidability of Verification under PS 2.0", Programming Languages and Systems (ESOP 2021), Lecture Notes in Computer Science 12648, pp. 1–29, 2021, <https://doi.org/10.1007/978-3-030-72019-3_1>; read in arXiv:2007.09944v5, <https://arxiv.org/abs/2007.09944v5>: Section 2 (program syntax, PS 2.0, consistency and the reachability problem) and Theorem 3.1 in Section 3 ("Undecidability of Consistent Reachability in PS 2.0"), in the numbering of that version.
