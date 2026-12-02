# Conflicting obligations are inconsistent in SDL and explode in every normal deontic logic

A conflict of obligations is a situation with two or more obligations that cannot all be fulfilled, the paradigm being a pair $\mathsf{O}\varphi$, $\mathsf{O}\neg\varphi$ arising, for example, from two incompatible promises.

Standard deontic logic rules such pairs out by fiat, and simply dropping its no-conflict axiom does not help: any logic that keeps the core of a normal modal logic turns a single conflict into the obligatoriness of everything.

**Theorem.**

1. In standard deontic logic, $\vdash\neg(\mathsf{O}\varphi\wedge\mathsf{O}\neg\varphi)$ for every $\varphi$; hence the premises $\mathsf{O}\varphi$ and $\mathsf{O}\neg\varphi$ are jointly inconsistent.
2. (Deontic explosion.) Let $\mathsf{L}$ be any normal modal logic for $\mathsf{O}$, that is, any logic containing classical propositional logic and all instances of $\mathsf{O}(\varphi\to\psi)\to(\mathsf{O}\varphi\to\mathsf{O}\psi)$ and closed under modus ponens and necessitation, with or without NC. Then for all $\varphi,\psi$: $\mathsf{O}\varphi,\mathsf{O}\neg\varphi\vdash_{\mathsf{L}}\mathsf{O}\psi$.

**Why.** Part 1 is the axiom NC, $\mathsf{O}\varphi\to\neg\mathsf{O}\neg\varphi$, rewritten. For part 2, a normal modal logic validates the aggregation principle $(\mathsf{O}\varphi\wedge\mathsf{O}\psi)\to\mathsf{O}(\varphi\wedge\psi)$ ($\mathsf{O}$-C) and the rule $\mathsf{O}$-RM (if $\vdash\chi\to\psi$ then $\vdash\mathsf{O}\chi\to\mathsf{O}\psi$); aggregation collapses the two conflicting obligations into the single impossible obligation $\mathsf{O}(\varphi\wedge\neg\varphi)$, and $\mathsf{O}$-RM applied to the tautology $(\varphi\wedge\neg\varphi)\to\psi$ yields $\mathsf{O}\psi$.

**Consequences for conflict-tolerant logics.** A logic that admits consistent conflicts must reject NC and at least one ingredient of the explosion:

- *non-aggregative* deontic logics invalidate $\mathsf{O}$-C;
- *inheritance-free* deontic logics keep only a weakened form of $\mathsf{O}$-RM;
- *paraconsistent* deontic logics keep the modal part of SDL but give up classical negation, using non-classical worlds where both $p$ and $\neg p$ may hold.

**Limit of the wholesale strategies.** With premises $\mathsf{O}j$, $\mathsf{O}\neg j$, $\mathsf{O}t$ and $\mathsf{O}(t\to l)$, where $t$ and $l$ are compatible with both $j$ and $\neg j$, each of the three strategies above also blocks the intuitively correct conclusion $\mathsf{O}l$. This motivates accounts that restrict the classical principles only where obligations are actually in conflict, such as the conflict and disjunctive accounts of obligation from a set of imperatives.

## Depends on

- [Standard deontic logic](standard-deontic-logic.md)
- [Theorems of a normal modal logic](../derivable.md)

## Proof depends on

- [Standard deontic logic](standard-deontic-logic.md)
- [Theorems of a normal modal logic](../derivable.md)

## Expansion

The argument for part 2 uses two derived principles of every normal modal logic, the rule O-RM and the aggregation theorem O-C. Neither has a page of its own. A good expansion adds a page deriving O-RM from the K axiom and necessitation (as in SEP §2.1) and a page deriving aggregation from the K axiom, necessitation and the tautology p -> (q -> (p and q)); this page would then list both under its proof prerequisites.

## Sources

- P. McNamara and F. Van De Putte, "Deontic Logic", *Stanford Encyclopedia of Philosophy*, Fall 2024 Edition (entry first published 2006, substantive revision 2021), [source text](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/), §2.1 (NC; derivation of the rule $\mathsf{O}$-RM from $\mathsf{O}$-K and $\mathsf{O}$-NEC), §6.4 (conflicting obligations are inconsistent in SDL by NC; deontic explosion DEX in every normal modal logic, via $\mathsf{O}$-RM and the aggregation rule $\mathsf{O}$-C; non-aggregative, inheritance-free and paraconsistent deontic logics; the four-premise example with $\mathsf{O}l$).
- J. F. Horty, "Reasoning with moral conflicts", *Noûs* 37(4) (2003), 557–605, doi:[10.1046/j.1468-0068.2003.00452.x](https://doi.org/10.1046/j.1468-0068.2003.00452.x), §3.1 (agglomeration and its role in deriving inconsistent oughts from conflicts).
