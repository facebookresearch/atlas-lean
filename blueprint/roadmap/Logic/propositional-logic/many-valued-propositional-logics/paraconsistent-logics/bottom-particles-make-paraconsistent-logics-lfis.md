# Bottom particles make paraconsistent logics LFIs

This page asks when a paraconsistent logic that agrees with classical logic on negation-free formulas is automatically a logic of formal inconsistency. It also asks which formula then expresses consistency, given a formula that derives everything.

**Setting.** A logic is a pair $\mathbf{L}=\langle\mathrm{For},\Vdash\rangle$ of a set of formulas, containing a unary connective $\neg$, and a consequence relation between sets of formulas and formulas. Here $\Gamma$ ranges over sets of formulas (theories) and $A,B,C$ over formulas. A comma between sets and formulas on the left of $\Vdash$ denotes their union, so $\Gamma,C$ stands for $\Gamma\cup\{C\}$, and $\Gamma\not\Vdash B$ means that $\Gamma\Vdash B$ fails. A theory $\Gamma$ is *trivial* if $\Gamma\Vdash B$ for every $B$, and *explosive* if $\Gamma,A,\neg A\Vdash B$ for all $A,B$. A logic is explosive when all of its theories are, and the *principle of explosion* (PPS) says that $\mathbf{L}$ is explosive. $\mathbf{L}$ is *paraconsistent* if (PL1) there are $\Gamma,A,B$ with $\Gamma\Vdash A$, $\Gamma\Vdash\neg A$ and $\Gamma\not\Vdash B$.

Let $\Delta(A)$ be a set of formulas depending only on $A$. A theory $\Gamma$ is *gently explosive* (with respect to $\Delta$) if (1) for some $A$, neither $\Delta(A)\cup\{A\}$ nor $\Delta(A)\cup\{\neg A\}$ is trivial, and (2) $\Gamma,\Delta(A),A,\neg A\Vdash B$ for all $A$ and $B$. A logic is gently explosive when all its theories are, and the *gentle principle of explosion* says that $\mathbf{L}$ is gently explosive. An *LFI* is a logic in which PPS fails but the gentle principle of explosion holds. Consistency is *expressed by* $\circ A$ when $\mathbf{L}$ is gently explosive with respect to $\Delta(A)=\{\circ A\}$.

A formula $C$ is a *bottom particle* if $\Gamma,C\Vdash B$ for every $\Gamma$ and $B$. $\mathbf{L}$ is *positively preserving* relative to classical logic if both have the same negation-free formulas, those not containing $\neg$, and the same consequences among them. In particular, the formulas of $\mathbf{L}$ include those built with the classical binary connectives $\to$ (implication) and $\vee$ (disjunction).

**Theorem.** Every paraconsistent logic that is positively preserving relative to classical logic and has a bottom particle $\bot$ is an LFI, with consistency expressed by $\circ A:=(A\to\bot)\vee(\neg A\to\bot)$.

## Depends on

- [Paraconsistent logic](paraconsistent-logic.md)
- [Logics of formal inconsistency](logics-of-formal-inconsistency.md)
- [C-systems based on a logic](c-systems-based-on-a-logic.md)

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §2.6 (Fact 2.19).
