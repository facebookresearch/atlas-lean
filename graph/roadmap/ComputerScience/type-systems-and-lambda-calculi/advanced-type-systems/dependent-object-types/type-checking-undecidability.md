# Undecidability of type checking in D<:

An instance consists of a context $\Gamma$, a term $t$ and a proposed type
$T$ in $D_{<:}$ with its full, mutually defined typing and subtyping rules.
The context is a finite list of bindings $x:S$, possibly empty, with no
repeated name. Each $S$ may refer only to earlier bindings. The free
variables of $t$ and $T$, including those in annotations, must belong to
$\Gamma$. Bound names are immaterial up to $\alpha$-conversion.

The question is whether $\Gamma \vdash t : T$ is derivable. No multi-stack
Turing machine halts on every input and returns $1$ exactly for yes-instances.

**Input convention.** Use natural numbers in binary. Read a positive
number from its most significant bit: after the initial $1$ come the
context, $t$ and $T$, in order. Write a name or list length $n$ as $1^n0$.
The context starts with its length, followed by each name and its type,
oldest binding first.

For each type or term, write the three-bit index of its constructor
(starting at zero) followed by its arguments in the displayed order:

- Types: $\top$, $\bot$, $\{A:S..U\}$, $x.A$, $\forall(x:S)\,U$.
- Terms: $x$, $\{A=T\}$, $\lambda(x:S)\,t$, $x\,y$, $\mathtt{let}\ x=t\ \mathtt{in}\ u$.

Here $x,y$ are names, not term codes, and the single label $A$ takes no
bits. A binder scopes only over its body, not its annotation or defining
term. Reject zero, incomplete or ill-scoped inputs, repeated context names,
unused constructor indices and trailing bits.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Subtyping in full F-sub is undecidable](../subtyping-in-full-f-sub-is-undecidable.md) for the arrow-free fragment, whose rules there are declarative, with reflexivity and transitivity. Use the same coding for $(\Gamma,S,U)$, with type constructors $\top$, $X$, $\forall X <: S.\,U$ in that order and upper bounds in place of context types.
- [Tag typing in D<: reflects arrow-free F-sub subtyping](tag-typing-reflects-subtyping.md) for the reverse implication. The reduction sends each valid triple to the code of the displayed tag judgement there, keeping the variable numbers, and every malformed source code to zero.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Two prerequisites of the reduction have no page yet:

- preservation of subtyping by the arrow-free translation (§4.2, Theorem 3, used as in the proof of Theorem 13, p. 9:13), one of the steps the [companion subtyping node](subtyping-in-d-sub-is-undecidable.md) lists in its own Expansion;
- the passage from the normal-form judgement concluded by Theorem 15 to the declarative judgement of the linked $F_{<:}$ page, for arrow-free types. The source states that $F_{<:}$ subtyping is equivalent to $F_{<:}$ normal form (Theorem 1, p. 9:4, credited to Curien and Ghelli) and that the normal form defines the same calculus (§4.6, p. 9:9).

A good expansion links the first from the page the companion node's expansion adds, and the second from a page resting on a read source.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, [*Undecidability of $D_{<:}$ and Its Decidable Fragments*](https://plg.uwaterloo.ca/~olhotak/pubs/popl20.pdf), *PACMPL* 4 (POPL), article 9 (2020), author-hosted published version: §2 and §3, Figure 3 (scope and judgement); §4.1, Definition 6 (reduction); §4.2, Theorem 3 and §4.3, Theorem 5 (preservation and arrow-free source problem); §4.7, Theorems 15–16 and their proofs, p. 9:13 (tag reduction and undecidability). The binary format above represents the paper's inputs here; the paper does not prescribe a bit layout.
- Hu and Lhoták, [same work, arXiv:1908.05294v1](https://arxiv.org/abs/1908.05294v1) (2019), §4.7, Theorems 15–16, p. 1:13 (same reduction and conclusion).
