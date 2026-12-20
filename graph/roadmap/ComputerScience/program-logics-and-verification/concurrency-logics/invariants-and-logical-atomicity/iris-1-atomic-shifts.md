# Atomic shifts in Iris 1.0

Fix a logical type $X$, an atomic precondition $\alpha:X\to\mathrm{Prop}$, an atomic postcondition $\beta:X\times\mathrm{Val}\to\mathrm{Prop}$, a module mask $M$ and a shared mask $E$. The client supplies an assertion $P$, a postcondition $Q:X\times\mathrm{Val}\to\mathrm{Prop}$, a frame $R:X\to\mathrm{Prop}$ and a mask $D$. Thus $x:X$ may occur in $\alpha,\beta,R,Q$, while the return value $v:\mathrm{Val}$ may occur in $\beta,Q$.

Write $A=\top\setminus M$ and $B=A\setminus D$. The masks $M,E,D$ correspond to $\mathcal{E}_M,\mathcal{E},\mathcal{E}_R$ in Figure 13. With $\#$ denoting disjointness and $\mathrm{VS}_{A,B}$ a view shift from mask $A$ to mask $B$, the client's *atomic shift* for these fixed $\alpha,\beta,M,E$ is

$$
\begin{aligned}
S(P,Q,R,D)\;\triangleq\;&\mathrm{timeless}(P)\land D\mathrel{\#}(E\cup M)\\
 &{}\land\mathrm{VS}_{A,B}\bigl(P,\exists x.\,\alpha(x)\ast R(x)\bigr)\\
 &{}\land\mathrm{VS}_{B,A}\bigl(\exists x.\,\alpha(x)\ast R(x),P\bigr)\\
 &{}\land\bigl(\forall x,v.\,\mathrm{VS}_{B,A}\bigl(\beta(x,v)\ast R(x),Q(x,v)\bigr)\bigr).
\end{aligned}
$$

At a possible linearization point, the opening shift exposes $\alpha(x)$ together with the client's frame $R(x)$ for some $x$. The aborting shift recovers $P$ from that existential package. The committing shift uses the same $x$ in $\beta$, $R$ and $Q$. The client cannot rely on the module's invariants and may disable only its own mask $D$, not the shared invariants. The client mask may be empty.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)
- [Masked view shifts in Iris 1.0](iris-1-masked-view-shifts.md)
- [Timelessness in Iris 1.0](iris-1-timelessness.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Nested invariant openings can leave only one physical step to discharge a later. The timelessness requirement on $P$ allows VSTIMELESS to be used in this situation (§7.1, p. 11).

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §7.1, pp. 10-11, equations (5)-(8), Figure 13 and the discussions of the three masks and timelessness.
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning (Technical Appendix)*](https://plv.mpi-sws.org/iris/appendix.pdf), 2 February 2015, §6, p. 11 (the bidirectional view shift as the conjunction of the two view shifts).
