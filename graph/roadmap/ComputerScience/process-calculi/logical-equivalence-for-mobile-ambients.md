# Logical equivalence for mobile ambients is undecidable

Two processes of the Ambient calculus are logically equivalent when they satisfy the same formulas of the Ambient Logic. This equivalence is undecidable on the full calculus with replication, although it is decidable on the image-finite fragment, and on a smaller syntactic subfragment it coincides with structural congruence extended by an eta law.

**Setting (Hirschkoff, Lozes and Sangiorgi).** The calculus MA (Mobile Ambients) considered here is asynchronous, communicates names only and has no restriction operator. Its processes are built from $\mathbf{0}$, parallel composition $P \mid Q$, replication $!P$, ambients $n[P]$, capability prefixes $\mathsf{in}\, n.P$, $\mathsf{out}\, n.P$ and $\mathsf{open}\, n.P$, input of a name and asynchronous output of a name; structural congruence $\equiv$ is the smallest congruence with $P \mid \mathbf{0} \equiv P$, commutativity and associativity of $\mid$, $!P \equiv\, !P \mid P$, $!\mathbf{0} \equiv \mathbf{0}$, $!(P \mid Q) \equiv\, !P \mid !Q$ and $!!P \equiv\, !P$, and reduction is given by the rules Red-Open, Red-In, Red-Out, Red-Com, Red-Par, Red-Amb and Red-Str (Table 1); $\Longrightarrow$ is the reflexive and transitive closure of reduction. The Ambient Logic AL has the propositional connectives, universal quantification over names, a temporal modality $\Diamond \mathcal{A}$ ("after zero or more reductions, $\mathcal{A}$ holds": $P \models \Diamond \mathcal{A}$ iff $P \Longrightarrow P'$ and $P' \models \mathcal{A}$ for some $P'$, Definition 2.4), the spatial connectives $\mathbf{0}$, $\mathcal{A} \mid \mathcal{B}$ and $n[\mathcal{A}]$, and their adjuncts $\mathcal{A} \triangleright \mathcal{B}$ and $\mathcal{A} @ n$; for example, $P \models \mathcal{A}_1 \mid \mathcal{A}_2$ when $P \equiv P_1 \mid P_2$ with $P_i \models \mathcal{A}_i$. Closed processes $P$ and $Q$ are *logically equivalent*, $P =_L Q$, if they satisfy the same closed formulas.

**Theorem (Hirschkoff, Lozes and Sangiorgi).** Logical equivalence $=_L$ is an undecidable relation on MA.

On the image-finite fragment $\mathrm{MA}_{\mathrm{IF}}$, the same paper derives decidability of $=_L$ from its inductive characterization, which holds on all of MA (Corollary 4.20). On the syntactic subfragment $\mathrm{MA}_{\mathrm{sIF}}$ (Definition 5.2) it shows that $=_L$ coincides with structural congruence extended by the eta law (Corollary 5.10), and notes that this approach does not apply to $\mathrm{MA}_{\mathrm{IF}}$.

## Depends on


- [Decidability by multi-stack machines](../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Syntax of public asynchronous Mobile Ambients](public-mobile-ambient-syntax.md)

## Proof depends on


- [Halting is undecidable](../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Encoding a binary word as nested ambient cells](ambient-word-context.md)
- [Growing tape ribbon in Mobile Ambients](ambient-growing-ribbon.md)
- [Work tape ribbon in Mobile Ambients](ambient-work-ribbon.md)

## Expansion

The tape is represented by a [word context](ambient-word-context.md) of nested cells. The [growing ribbon](ambient-growing-ribbon.md) places the active extensor at the end of the word, and the [work ribbon](ambient-work-ribbon.md) provides a slot between the tape prefix and suffix. The remaining encoding must specify how these ribbon forms evolve, how a machine and input word give a process in the syntactic image-finite fragment, and how sequences of reductions simulate individual machine transitions.

The correctness step constructs the two processes $P_0$ and $P_1$ from the machine $\mathcal{M}$ and input $w$, with different growing-ribbon lengths. It must show that $P_0\Longrightarrow P_1$ always and that $P_1\Longrightarrow P_0$ holds exactly when $\mathcal{M}$ accepts $w$ on a finite tape of the form $w\mathsf{ff}^{N}$ for some integer $N\ge 0$, obtained by appending $N$ copies of the digit $\mathsf{ff}$. The final step identifies $\mathsf{open}\,n.P_0 =_L \mathsf{open}\,n.P_1$ with mutual reachability of $P_0$ and $P_1$, so a decision procedure for logical equivalence would decide machine acceptance.

## Sources

- Daniel Hirschkoff, Étienne Lozes and Davide Sangiorgi, *Separability in the Ambient Logic*, Logical Methods in Computer Science 4(3), 2008, https://doi.org/10.2168/LMCS-4(3:4)2008; the syntax of MA and the Ambient Logic, the satisfaction relation, and the undecidability theorem for logical equivalence in the section on undecidability, read in arXiv:0806.3849v2. Locators in arXiv:0806.3849v2: Table 2.1, Table 1 and Table 2 (syntax, reduction and formulas), Definitions 2.4 and 2.6, Corollary 4.20, Definition 5.2, Corollary 5.10 and Theorem 6.14.
