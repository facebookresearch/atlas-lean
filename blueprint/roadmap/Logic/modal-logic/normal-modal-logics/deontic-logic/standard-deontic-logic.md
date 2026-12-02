# Standard deontic logic

Standard deontic logic (SDL) reads the box of a normal modal logic as "it is obligatory that".

It adds one distinctively deontic axiom, that a proposition and its negation are never both obligatory, and its possible-worlds semantics evaluates obligation at the worlds that are acceptable from the current one. Requiring every world to have at least one acceptable world is exactly what makes the no-conflict axiom valid.

**Syntax and axioms.** Formulas are built from propositional variables by the classical connectives and a unary operator $\mathsf{O}$, read "it is obligatory that". Permission and prohibition are defined by $\mathsf{P}\varphi := \neg\mathsf{O}\neg\varphi$ and $\mathsf{F}\varphi := \mathsf{O}\neg\varphi$. SDL is the least set of formulas that contains

- every tautology (TAUT),
- every instance of $\mathsf{O}(\varphi\to\psi)\to(\mathsf{O}\varphi\to\mathsf{O}\psi)$ ($\mathsf{O}$-K),
- every instance of $\mathsf{O}\varphi\to\neg\mathsf{O}\neg\varphi$ (NC, "no conflicts"),

and is closed under modus ponens and necessitation (from $\vdash\varphi$ infer $\vdash\mathsf{O}\varphi$). Writing $\Box$ for $\mathsf{O}$ and $\Diamond$ for $\neg\Box\neg$, NC is the axiom D, $\Box\varphi\to\Diamond\varphi$, so SDL is the normal modal logic $\mathbf{K}\oplus\{\text{all instances of D}\}$, often called KD. Among its theorems and derived rules are $\neg\mathsf{O}\bot$, $\mathsf{O}\top$, $\mathsf{O}(\varphi\wedge\psi)\to(\mathsf{O}\varphi\wedge\mathsf{O}\psi)$ and the rule $\mathsf{O}$-RM: if $\vdash\varphi\to\psi$ then $\vdash\mathsf{O}\varphi\to\mathsf{O}\psi$.

**Semantics.** A standard deontic model is a Kripke model $M=(W,A,V)$ whose relation $A$ is *serial*: for every world $i$ there is a world $j$ with $A\,i\,j$ (read: $j$ is acceptable from the standpoint of $i$). The connectives are classical at each world, and $\mathsf{O}\varphi$ holds at $i$ if and only if $\varphi$ holds at every $j$ with $A\,i\,j$. A formula is valid when it holds at every world of every such model. An equivalent presentation assigns to each world $\alpha$ a nonempty set $f(\alpha)$ of ideal worlds, with $\mathsf{O}\varphi$ true at $\alpha$ iff $\varphi$ is true throughout $f(\alpha)$.

**Soundness.** Every theorem of SDL is valid in every standard deontic model. For NC this is seriality at work: if $\mathsf{O}\varphi$ holds at $i$, choose an acceptable world $j$; then $\varphi$ holds at $j$, so $\mathsf{O}\neg\varphi$ cannot hold at $i$, since it would make $\neg\varphi$ true at $j$ as well.

**Examples and limits.**

- The formula $\mathsf{O}(\mathsf{O}\varphi\to\varphi)$ ("obligations ought to be fulfilled") is not a theorem of SDL. It is valid on serial models that also satisfy *secondary seriality*: every acceptable world is acceptable from itself.
- Two promises, to meet Jones and not to meet Jones, are naturally represented by $\mathsf{O}j$ and $\mathsf{O}\neg j$; these premises are jointly inconsistent in SDL because of NC. Conflict-tolerant alternatives must give up NC and more (see the page on deontic explosion).
- SDL is monadic: it has no primitive conditional obligation, and representing conditional obligations by $\mathsf{O}(p\to q)$ or $p\to\mathsf{O}q$ leads to the difficulties discussed under Chisholm's puzzle.

## Depends on

- [Theorems of a normal modal logic](../derivable.md)
- [Axiom D](../../kripke-semantics/axiom-d.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Satisfaction in a Kripke model](../../kripke-semantics/satisfies.md)
- [Global validity in a Kripke model](../../kripke-semantics/valid.md)

## Proof depends on

- [Soundness of modal Hilbert systems for Kripke models](../valid.md)
- [Axiom D is valid on serial Kripke models](../../kripke-semantics/valid-axiom-d.md)

## Expansion

The soundness clause follows from the existing pages: soundness of $\mathbf{K}\oplus\Lambda$ for Kripke models in which every member of $\Lambda$ is valid, applied with $\Lambda$ the instances of D, and validity of D on serial models. No completeness claim is made on this page; a completeness theorem for KD with respect to serial frames would need its own source and page.

## Sources

- P. McNamara and F. Van De Putte, "Deontic Logic", *Stanford Encyclopedia of Philosophy*, Fall 2024 Edition (entry first published 2006, substantive revision 2021), [source text](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/), §2.1 and note 20 (SDL is the normal modal logic called D or KD, NC being the D axiom; SDL axiomatized by TAUT, $\mathsf{O}$-K, NC, MP and $\mathsf{O}$-NEC; derived $\mathsf{O}$-OD, $\mathsf{O}$-M, $\mathsf{O}$-N, $\mathsf{O}$-RM, $\mathsf{O}$-RE; the axiom $\mathsf{O}$-U is not a theorem), §2.3 (serial acceptability semantics, validity of NC by seriality, secondary seriality for $\mathsf{O}$-U), §4.1 (Chisholm's puzzle).
- J. F. Horty, "Reasoning with moral conflicts", *Noûs* 37(4) (2003), 557–605, doi:[10.1046/j.1468-0068.2003.00452.x](https://doi.org/10.1046/j.1468-0068.2003.00452.x), Appendix A.2 (standard deontic models $\langle W,f,v\rangle$ with $f(\alpha)\neq\emptyset$; SDL is a normal modal logic).
