# Conflicting obligations are inconsistent in SDL and explode in every normal deontic logic

A conflict of obligations is a situation with two or more obligations that cannot all be fulfilled, the paradigm being a pair $\mathsf{O}\varphi$, $\mathsf{O}\neg\varphi$ arising, for example, from two incompatible promises.

Standard deontic logic rules such pairs out by its no-conflict axiom, and simply dropping that axiom does not help: any logic that keeps the core of a normal modal logic turns a single conflict into the obligatoriness of everything.

**Theorem.**

1. In standard deontic logic, $\vdash\neg(\mathsf{O}\varphi\wedge\mathsf{O}\neg\varphi)$ for every $\varphi$; hence the premises $\mathsf{O}\varphi$ and $\mathsf{O}\neg\varphi$ are jointly inconsistent.
2. (Deontic explosion.) Let $\Lambda$ be any set of formulas, with or without the instances of NC, and let $\mathsf{L}=\mathbf{K}\oplus\Lambda$ be the normal modal logic it generates, with $\mathsf{O}$ as its box. Then for all $\varphi,\psi$, the formula $\mathsf{O}\psi$ is a local consequence of the hypotheses $\{\mathsf{O}\varphi,\mathsf{O}\neg\varphi\}$ in $\mathsf{L}$: $\mathsf{O}\varphi,\mathsf{O}\neg\varphi\vdash_{\mathsf{L}}\mathsf{O}\psi$.

**Why.** Part 1 is the axiom NC, $\mathsf{O}\varphi\to\neg\mathsf{O}\neg\varphi$, rewritten. For part 2, a normal modal logic proves the aggregation principle $(\mathsf{O}\varphi\wedge\mathsf{O}\chi)\to\mathsf{O}(\varphi\wedge\chi)$ ($\mathsf{O}$-C) and is closed under the rule $\mathsf{O}$-RM (if $\vdash\chi\to\psi$ then $\vdash\mathsf{O}\chi\to\mathsf{O}\psi$); aggregation collapses the two conflicting obligations into the single impossible obligation $\mathsf{O}(\varphi\wedge\neg\varphi)$, and $\mathsf{O}$-RM applied to the tautology $(\varphi\wedge\neg\varphi)\to\psi$ yields $\mathsf{O}\psi$.

**Consequences for conflict-tolerant logics.** Call a deontic logic *conflict-tolerant* if a conflict $\mathsf{O}\varphi$, $\mathsf{O}\neg\varphi$ is consistent in it and does not make everything obligatory. A conflict-tolerant logic must reject NC and at least one ingredient of the explosion:

- *non-aggregative* deontic logics invalidate $\mathsf{O}$-C;
- *inheritance-free* deontic logics keep only a weakened form of $\mathsf{O}$-RM;
- *paraconsistent* deontic logics keep the modal part of SDL but give up classical negation, using non-classical worlds where both $p$ and $\neg p$ may hold.

Rejecting NC alone is not enough: in $\mathbf{K}$ the set $\{\mathsf{O}j,\mathsf{O}\neg j\}$ is consistent (it holds at a world with no accessible worlds), yet part 2 applies to $\mathbf{K}$.

**Limit of the wholesale strategies.** With premises $\mathsf{O}j$, $\mathsf{O}\neg j$, $\mathsf{O}t$ and $\mathsf{O}(t\to l)$, where $t$ and $l$ are compatible with both $j$ and $\neg j$, each of the three strategies above also blocks the intuitively correct conclusion $\mathsf{O}l$. This motivates accounts that restrict the classical principles only where obligations are actually in conflict, such as the conflict and disjunctive accounts of obligation from a set of imperatives.

## Depends on

- [Standard deontic logic](standard-deontic-logic.md)
- [Theorems of a normal modal logic](../derivable.md)
- [Local consequence in a normal modal logic](../deduces.md)

## Proof depends on

- [The monotonicity rule for necessity](../box-imp-box.md)
- [Local consequence in a normal modal logic](../deduces.md)

## Expansion

The argument for part 2 also uses the aggregation theorem $\mathsf{O}$-C, $(\mathsf{O}\varphi\wedge\mathsf{O}\chi)\to\mathsf{O}(\varphi\wedge\chi)$, of every normal modal logic, obtained from the K axiom, necessitation and the tautology $\varphi\to(\chi\to(\varphi\wedge\chi))$. A good expansion adds a page stating and proving it and lists it here as a proof prerequisite, beside the monotonicity rule.

## Sources

- P. McNamara and F. Van De Putte, "Deontic Logic", *Stanford Encyclopedia of Philosophy*, Fall 2024 Edition (entry first published 2006, substantive revision 2021), [entry text](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/) and [notes](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/notes.html), §2.1 (NC; derivation of the rule $\mathsf{O}$-RM from $\mathsf{O}$-K and $\mathsf{O}$-NEC), §6.4 (conflicting obligations are inconsistent in SDL by NC; giving up NC is not sufficient; deontic explosion DEX in every normal modal logic, via $\mathsf{O}$-RM and the aggregation rule $\mathsf{O}$-C; non-aggregative, inheritance-free and paraconsistent deontic logics; the four-premise example with $\mathsf{O}l$).
- J. F. Horty, "Reasoning with moral conflicts", *Noûs* 37(4) (2003), 557–605, doi:[10.1046/j.1468-0068.2003.00452.x](https://doi.org/10.1046/j.1468-0068.2003.00452.x); published version posted on the author's publications page: [source text](http://www.horty.umiacs.io/articles/2001-rmc-pub.pdf), §3.1 (agglomeration and its role in deriving inconsistent oughts from conflicts).
