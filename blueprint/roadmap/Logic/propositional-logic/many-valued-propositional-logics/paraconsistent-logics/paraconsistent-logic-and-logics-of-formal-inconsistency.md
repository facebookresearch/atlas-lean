# Paraconsistent logics and logics of formal inconsistency

In classical logic a single contradiction makes every formula derivable.

A paraconsistent logic is one in which some contradictory theories are nevertheless not trivial. Logics of formal inconsistency (LFIs) refine this: contradictions do not explode in general, but they do explode once the consistency of the contradicted formula is added, so that consistency becomes something the language can express. Paraconsistency is defined as a property of a consequence relation, whatever its presentation; the C-systems of the source, for example, are given by axioms and rules rather than by truth tables.

**Setting.** A logic is a pair $\mathbf{L}=\langle\mathrm{For},\Vdash\rangle$ of a set of formulas, containing a unary connective $\neg$, and a consequence relation between sets of formulas and formulas. A theory $\Gamma$ is *contradictory* if $\Gamma\Vdash A$ and $\Gamma\Vdash\neg A$ for some $A$; *trivial* if $\Gamma\Vdash B$ for every $B$; and *explosive* if $\Gamma,A,\neg A\Vdash B$ for all $A,B$. A logic is contradictory, trivial or explosive when all of its theories are. A logic is *finitely trivializable* if it has a finite trivial theory, and a formula $C$ is a *bottom particle* if $\Gamma,C\Vdash B$ for every $\Gamma$ and $B$. The *principle of explosion* (PPS) says that $\mathbf{L}$ is explosive; the *principle of non-contradiction* (PNC) says that $\mathbf{L}$ is non-contradictory.

**Paraconsistency.** $\mathbf{L}$ is *paraconsistent* if

- (PL1) there are $\Gamma,A,B$ with $\Gamma\Vdash A$, $\Gamma\Vdash\neg A$ and $\Gamma\not\Vdash B$; equivalently, when $\Vdash$ is reflexive and transitive,
- (PL2) there are $\Gamma,A,B$ with $\Gamma,A,\neg A\not\Vdash B$, that is, PPS fails.

Paraconsistency is thus the failure of explosion, not the failure of non-contradiction: most paraconsistent logics in the literature are themselves non-contradictory.

**Gentle explosion and LFIs.** Let $\Delta(A)$ be a set of formulas depending only on $A$. A theory $\Gamma$ is *gently explosive* (with respect to $\Delta$) if

1. for some $A$, neither $\Delta(A)\cup\{A\}$ nor $\Delta(A)\cup\{\neg A\}$ is trivial, and
2. $\Gamma,\Delta(A),A,\neg A\Vdash B$ for all $A$ and $B$;

it is *finitely* gently explosive when every $\Delta(A)$ is finite, and a logic is (finitely) gently explosive when all its theories are. An **LFI** is a logic in which PPS fails but the gentle principle of explosion holds. When $\Delta(A)=\{\circ A\}$ for a unary connective $\circ$, the formula $\circ A$ expresses the consistency of $A$.

**C-systems.** $\mathbf{L}_1$ is *positively preserving* relative to $\mathbf{L}_2$ if both have the same negation-free formulas and the same consequences among them. $\mathbf{L}_1$ is a *C-system based on* $\mathbf{L}_2$ if $\mathbf{L}_1$ is an LFI in which consistency or inconsistency is expressed by object-language operators, $\mathbf{L}_2$ is not paraconsistent, and $\mathbf{L}_1$ is positively preserving relative to $\mathbf{L}_2$.

**Fact.** Every paraconsistent logic that is positively preserving relative to classical logic and has a bottom particle $\bot$ is an LFI, with consistency expressed by $\circ A:=(A\to\bot)\vee(\neg A\to\bot)$.

**Examples and limits.** Classical logic is not an LFI, because PPS holds in it. The three-valued logic Pac is paraconsistent but not an LFI, because it is not finitely trivializable; its extension J3 (called LFI1 when presented with $\circ$ primitive) is an LFI.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §2, opening (contradictory, trivial and explosive theories, D1–D3), §2.1 (contradictory, trivial and explosive logics, D4–D6; PNC, PNT, PPS; Facts 2.5, 2.6), §2.2 (definitions PL1 and PL2; Fact 2.7; most paraconsistent logics in the literature are non-contradictory), §2.3 (finitely trivializable logics D7; bottom particles D8), §2.4 (gently explosive theories D15–D18; LFIs, definition D20; classical logic, Pac and J3/LFI1 as examples), §2.6 (positively preserving logics D27; Fact 2.19; C-systems D28), §3.1 (C-systems presented axiomatically, by their syntactical consequence relations).
