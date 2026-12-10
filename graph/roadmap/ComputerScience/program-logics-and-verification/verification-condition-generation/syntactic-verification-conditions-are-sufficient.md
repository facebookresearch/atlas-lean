# Syntactic verification conditions are sufficient

Let $\{P\}\, C\, \{Q\}$ be a properly annotated specification and $c$ the command $C$ with its annotations removed. Let $\mathcal{T}$ be a proof system for the assertion language. Derivability in the Hoare logic over $\mathcal{T}$ uses the assignment axiom $\{Q[E/V]\}\ V := E\ \{Q\}$ with capture-avoiding substitution, the sequencing rule, the conditional rule, the while rule with an invariant, and the two rules of consequence, precondition strengthening and postcondition weakening, whose implications between assertions must be provable in $\mathcal{T}$.

**Theorem.** If every [syntactic verification condition](syntactic-verification-conditions.md) of $\{P\}\, C\, \{Q\}$ is provable in $\mathcal{T}$, then $\{P\}\, c\, \{Q\}$ is derivable in the Hoare logic over $\mathcal{T}$.

## Remarks

The source's claims beyond the statement above. M. Gordon, *Background reading on Hoare Logic*, Section 3.5: "It is easy to show that the verification conditions are not necessary, i.e. that the verification conditions for $\{P\}C\{Q\}$ not being provable doesn't imply that $\vdash \{P\}C\{Q\}$ cannot be deduced. For example, the verification conditions from the annotated specification $\{T\}\ \mathtt{WHILE}\ F\ \mathtt{DO}\ \{F\}\ X:=0\ \{T\}$ are not provable, but this Hoare triple is provable in Hoare logic."

## Sources

- M. Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer Laboratory, 2016, <https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>: Section 3.5 (the theorem, proved by induction on the command, and the non-necessity example).
