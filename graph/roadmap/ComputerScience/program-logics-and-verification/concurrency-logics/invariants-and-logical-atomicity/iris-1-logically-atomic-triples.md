# Logically atomic triples in Iris 1.0

A *logically atomic triple* in Iris 1.0 specifies an expression by what it must do for every client that supplies an atomic shift. The expression need not execute in a single physical step.

Fix an expression $e:\mathrm{Exp}$, a logical type $X$, an atomic precondition $\alpha:X\to\mathrm{Prop}$ and an atomic postcondition $\beta:X\times\mathrm{Val}\to\mathrm{Prop}$. Let $M$ be the module mask and $E$ the shared mask. Write $S(P,Q,R,D)$ for the atomic shift defined in [Atomic shifts in Iris 1.0](iris-1-atomic-shifts.md) with these $\alpha,\beta,M,E$. It takes a client precondition $P:\mathrm{Prop}$, a postcondition $Q:X\times\mathrm{Val}\to\mathrm{Prop}$, a frame $R:X\to\mathrm{Prop}$ and a client mask $D$.

The triple is defined by

$$
\begin{aligned}
\langle x.\,\alpha(x)\rangle\ e\ \langle v.\,\beta(x,v)\rangle^{M}_{E}
\;\triangleq\;& M\mathrel{\#}E\ \land\\
 &\square\Bigl(\forall P,Q,R,D.\ S(P,Q,R,D)\Rightarrow
 \{P\}\ e\ \{v.\,\exists x.\,Q(x,v)\}_{\top}\Bigr).
\end{aligned}
$$

Here $M\mathrel{\#}E$ means that the masks are disjoint; either may be empty. The always modality $\square$ covers the entire universal assertion. The Hoare triple uses the full mask $\top$. For the returned value $v:\mathrm{Val}$, its postcondition requires $Q(x,v)$ for some $x:X$.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)
- [Masked Hoare triples in Iris 1.0](iris-1-masked-hoare-triples.md)
- [Atomic shifts in Iris 1.0](iris-1-atomic-shifts.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Figure 14 includes consequence, framing, existential binding, conversion from physical atomicity, conversion to an ordinary triple for timeless $\alpha$ and the invariant rule [Invariants around logically atomic triples](invariants-around-logically-atomic-triples.md).

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §7.1, pp. 10-11, Figure 13 and the surrounding text (definition, variable scopes and masks), and Figure 14 (derived rules).
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://doi.org/10.1145/2676726.2676980), ACM proceedings edition, POPL 2015, pp. 637-650 (not read; unverified).
