# Specification inference by forward re-execution

For a program with procedure summaries and a seed set $S$ of symbolic heaps, $\mathrm{InferSpecs}(S)$ first runs $\mathrm{PreGen}(S)$. It reanalyses the program independently from each resulting $P$, this time without abduction. It returns exactly the pairs $(P,\mathcal Q)$ for which this second pass $\mathrm{PostGen}(P)$ returns $\mathcal Q$ rather than $\mathrm{fail}$.

The second pass starts with $(\mathrm{start},P)$ alone on its worklist and an empty reached set. Remove a pair $(\ell,c)$, record it if new and examine every outgoing call $x:=f(\vec e)$ to $\ell'$. Write $c=\exists\vec X.\Delta$.

- Try the specifications of $f$ in order. Substitute $\vec e$ for the formal parameters, giving $P',\mathcal Q'$. Apply $\mathrm{FrameAndAdapt}(\Delta,P',\mathcal Q')$, which uses framing, consequence and variable adaptation, not an extra anti-frame.
- Stop at the first success, with frame $F$ and instantiation $\vec e'$ for logical variables $\vec Y$. For each $Q\in\mathcal Q'$ add $(\ell',c')$ to the worklist, using a fresh $Z$, the call result $\mathrm{ret}$ and the abstraction $a$:

    $$c'=a\bigl(\exists\vec X Z.\,(Q\ast F)[Z/x][x/\mathrm{ret},(\vec e'[Z/x])/\vec Y]\bigr).$$

- If no specification matches an edge, return $\mathrm{fail}$ for this entire pass from $P$. This includes an edge with an empty summary.

Repeat until failure or exhaustion of the worklist. In the latter case return all $c$ reached at $\mathrm{finish}$. This set may be empty; it is not the failure signal. If no candidate survives, the inferred summary is empty.

## Depends on

- [Control-flow graphs with procedure summaries](control-flow-graphs-with-procedure-summaries.md)
- [Abstraction of symbolic heaps for procedure analysis](abstraction-for-procedure-analysis.md)
- [Bi-abductive generation of candidate preconditions](bi-abductive-precondition-generation.md)
- [Abstract separation logic](../abstract-separation-logic/abstract-separation-logic-rules.md)

## Proof depends on

None.

## Expansion

Separate the forward worklist from the filtering step. Specify the call adaptation required at line 12 of Algorithm 6, including the substitutions for logical variables. Section 4.3 describes the rules it must apply but omits a formal definition of $\mathrm{FrameAndAdapt}$.

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, §3.5, p. 35 (forward framing), §4.3, pp. 50–53, Algorithm 5, p. 51 (filtering), discussion on p. 52 (adaptation and stopping rule), and Algorithm 6, p. 53 (forward pass).
