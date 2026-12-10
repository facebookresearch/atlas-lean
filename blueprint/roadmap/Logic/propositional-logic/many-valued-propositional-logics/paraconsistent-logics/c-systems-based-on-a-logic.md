# C-systems based on a logic

This page defines when a logic of formal inconsistency counts as a C-system built on top of another logic. The defining conditions concern the base logic's negation-free part and how the new logic expresses consistency.

**Setting.** A logic is a pair $\mathbf{L}=\langle\mathrm{For},\Vdash\rangle$ of a set of formulas, containing a unary connective $\neg$, and a consequence relation between sets of formulas and formulas. Here $\Gamma$ ranges over sets of formulas (theories) and $A,B$ over formulas. A comma between sets and formulas on the left of $\Vdash$ denotes their union, so $\Gamma,A$ stands for $\Gamma\cup\{A\}$, and $\Gamma\not\Vdash B$ means that $\Gamma\Vdash B$ fails. A theory $\Gamma$ is *trivial* if $\Gamma\Vdash B$ for every $B$, and *explosive* if $\Gamma,A,\neg A\Vdash B$ for all $A,B$. A logic is explosive when all of its theories are, and the *principle of explosion* (PPS) says that $\mathbf{L}$ is explosive. $\mathbf{L}$ is *paraconsistent* if (PL1) there are $\Gamma,A,B$ with $\Gamma\Vdash A$, $\Gamma\Vdash\neg A$ and $\Gamma\not\Vdash B$.

Let $\Delta(A)$ be a set of formulas depending only on $A$. A theory $\Gamma$ is *gently explosive* (with respect to $\Delta$) if (1) for some $A$, neither $\Delta(A)\cup\{A\}$ nor $\Delta(A)\cup\{\neg A\}$ is trivial, and (2) $\Gamma,\Delta(A),A,\neg A\Vdash B$ for all $A$ and $B$. A logic is gently explosive when all its theories are, and the *gentle principle of explosion* says that $\mathbf{L}$ is gently explosive. An *LFI* is a logic in which PPS fails but the gentle principle of explosion holds. When $\Delta(A)=\{\circ A\}$ for a unary connective $\circ$, the formula $\circ A$ expresses the consistency of $A$.

$\mathbf{L}_1$ and $\mathbf{L}_2$ denote two logics. A formula is *negation-free* if it does not contain $\neg$.

**Definition.** $\mathbf{L}_1$ is *positively preserving* relative to $\mathbf{L}_2$ if both have the same negation-free formulas and the same consequences among them. $\mathbf{L}_1$ is a *C-system based on* $\mathbf{L}_2$ if $\mathbf{L}_1$ is an LFI in which consistency or inconsistency is expressed by object-language operators, $\mathbf{L}_2$ is not paraconsistent, and $\mathbf{L}_1$ is positively preserving relative to $\mathbf{L}_2$.

The C-systems of the source are given by axioms and rules rather than by truth tables.

## Depends on

- [Logics of formal inconsistency](logics-of-formal-inconsistency.md)
- [Paraconsistent logic](paraconsistent-logic.md)

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §2.6 (positively preserving logics D27; C-systems D28).
