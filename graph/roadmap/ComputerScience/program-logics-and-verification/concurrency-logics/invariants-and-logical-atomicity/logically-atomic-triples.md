# Logically atomic triples

A *logically atomic triple* in Iris 1.0 specifies an expression by what it must do for every client that supplies an atomic shift. The expression need not execute in a single physical step.

Fix an expression $e:\mathrm{Exp}$, a logical type $X$, an atomic precondition $\alpha:X\to\mathrm{Prop}$ and an atomic postcondition $\beta:X\times\mathrm{Val}\to\mathrm{Prop}$. Let $M$ be the module mask and $E$ the shared mask. The client supplies an assertion $P$, predicates $Q:X\times\mathrm{Val}\to\mathrm{Prop}$ and $R:X\to\mathrm{Prop}$, and a mask $D$. Thus $x:X$ may occur in $\alpha,\beta,R,Q$, while the return value $v:\mathrm{Val}$ may occur in $\beta,Q$.

Write $A=\top\setminus M$ and $B=A\setminus D$. This page uses $M,E,D$ for the source's $\mathcal{E}_M,\mathcal{E},\mathcal{E}_R$, respectively. With $\mathrm{VS}_{A,B}$ denoting a view shift from mask $A$ to mask $B$, abbreviate the client's *atomic shift* for these fixed $\alpha,\beta,M,E$ by

$$
\begin{aligned}
S(P,Q,R,D)\;\triangleq\;&\mathrm{timeless}(P)\land D\mathrel{\#}(E\cup M)\\
 &{}\land\mathrm{VS}_{A,B}\bigl(P,\exists x.\,\alpha(x)\ast R(x)\bigr)\\
 &{}\land\mathrm{VS}_{B,A}\bigl(\exists x.\,\alpha(x)\ast R(x),P\bigr)\\
 &{}\land\bigl(\forall x,v.\,\mathrm{VS}_{B,A}\bigl(\beta(x,v)\ast R(x),Q(x,v)\bigr)\bigr).
\end{aligned}
$$

At a possible linearization point, the opening shift exposes $\alpha(x)$ together with the client's frame $R(x)$ for some $x$. The aborting shift recovers $P$ from that existential package. The committing shift uses the same $x$ in $\beta$, $R$ and $Q$. The triple is

$$
\begin{aligned}
\langle x.\,\alpha(x)\rangle\ e\ \langle v.\,\beta(x,v)\rangle^{M}_{E}
\;\triangleq\;& M\mathrel{\#}E\ \land\\
 &\square\Bigl(\forall P,Q,R,D.\ S(P,Q,R,D)\Rightarrow
 \{P\}\ e\ \{v.\,\exists x.\,Q(x,v)\}_{\top}\Bigr).
\end{aligned}
$$

Here $\#$ means disjointness. The client cannot rely on the module's invariants and may disable only its own mask $D$, not the shared invariants. The disjointness tests impose no nonemptiness requirement. The Hoare triple always uses the full mask.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)
- [Masked view shifts in Iris 1.0](iris-1-masked-view-shifts.md)
- [Masked Hoare triples in Iris 1.0](iris-1-masked-hoare-triples.md)
- [Timelessness in Iris 1.0](iris-1-timelessness.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Nested invariant openings can leave only one physical step to discharge a later. The timelessness requirement on $P$ allows VSTIMELESS to be used in this situation (§7.1, p. 11). Figure 14 includes consequence, framing, existential binding, conversion from physical atomicity, conversion to an ordinary triple for timeless $\alpha$ and the invariant rule [Invariants around logically atomic triples](invariants-around-logically-atomic-triples.md).

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §7.1, pp. 10-11, equations (5)-(8) (client and module reasoning), Figure 13 and the surrounding text (both definitions, variable scopes and masks), and Figure 14 with the discussion of nested openings (motivation and derived rules).
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://doi.org/10.1145/2676726.2676980), ACM proceedings edition, POPL 2015, pp. 637-650 (not read; unverified).
