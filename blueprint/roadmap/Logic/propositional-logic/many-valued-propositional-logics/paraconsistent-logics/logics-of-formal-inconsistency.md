# Logics of formal inconsistency

This page defines the logics in which contradictions do not explode in general but do explode once the consistency of the contradicted formula is added, so that consistency becomes something the language can express.

**Setting.** A logic is a pair $\mathbf{L}=\langle\mathrm{For},\Vdash\rangle$ of a set of formulas, containing a unary connective $\neg$, and a consequence relation between sets of formulas and formulas. Here $\Gamma$ ranges over sets of formulas (theories) and $A,B$ over formulas. A comma between sets and formulas on the left of $\Vdash$ denotes their union, so $\Gamma,\Delta(A),A$ stands for $\Gamma\cup\Delta(A)\cup\{A\}$. A theory $\Gamma$ is *trivial* if $\Gamma\Vdash B$ for every $B$, and *explosive* if $\Gamma,A,\neg A\Vdash B$ for all $A,B$. A logic is trivial or explosive when all of its theories are. The *principle of explosion* (PPS) says that $\mathbf{L}$ is explosive.

**Definition.** Let $\Delta(A)$ be a set of formulas depending only on $A$. A theory $\Gamma$ is *gently explosive* (with respect to $\Delta$) if (1) for some $A$, neither $\Delta(A)\cup\{A\}$ nor $\Delta(A)\cup\{\neg A\}$ is trivial, and (2) $\Gamma,\Delta(A),A,\neg A\Vdash B$ for all $A$ and $B$. It is *finitely* gently explosive when every $\Delta(A)$ is finite, and a logic is (finitely) gently explosive when all its theories are. The *gentle principle of explosion* says that $\mathbf{L}$ is gently explosive. An **LFI** is a logic in which PPS fails but the gentle principle of explosion holds.

When $\Delta(A)=\{\circ A\}$ for a unary connective $\circ$, the formula $\circ A$ expresses the consistency of $A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §2.4 (gently explosive theories D15–D18; LFIs, definition D20).
