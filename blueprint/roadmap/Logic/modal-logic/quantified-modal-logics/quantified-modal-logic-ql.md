# Quantified modal logic $\mathbf{Q}L$

The quantified modal language has, for each $n$, the formulas whose free variables are among $x_0, \dots, x_{n-1}$. They are built from predicate applications $P(x_{i_1}, \dots, x_{i_k})$ of countably many predicate letters of every arity $k$, falsity $\bot$, conjunction $\wedge$, negation $\neg$, the box $\Box$ and the universal quantifier $\forall$, with $\to$, $\vee$, $\exists$ and $\Diamond$ defined as usual; there are no constants, function symbols or equality. *Classical predicate logic* $\mathbf{QCl}$ is the set of box-free formulas true in every classical predicate model with a nonempty domain.

For a set $\Lambda$ of propositional modal formulas, let $L = \mathsf{K} \oplus \Lambda$ be the least set of propositional modal formulas that contains the classical axioms $\varphi \to (\psi \to \varphi)$, $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$ and $\neg\neg\varphi \to \varphi$, the distribution axioms $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ and every member of $\Lambda$, and is closed under modus ponens and necessitation, with no rule of uniform substitution. The *quantified modal logic* $\mathbf{Q}L$ is the least set of formulas that

- contains $\mathbf{QCl}$;
- contains every theorem of $L$, its propositional letters read as nullary predicate letters;
- is closed under predicate substitution, the uniform replacement of predicate letters by formulas; modus ponens; generalization, from $\varphi$ to $\forall x\,\varphi$; and necessitation, from $\varphi$ to $\Box\varphi$.

## Remarks

In the source (Rybakov and Shkatov, Section 2.1), $L$ is any propositional normal modal logic and $\mathbf{Q}L = \mathbf{QCl} \oplus L$, where $\oplus$ is closure under predicate substitution, modus ponens, generalization and necessitation; the source's language has no $\bot$, and every normal modal logic is $\mathsf{K} \oplus \Lambda$ for some $\Lambda$, for instance $\Lambda = L$. Taking for $\Lambda$ the axioms of $\mathsf{T}$, $\mathsf{D}$, $\mathsf{K4}$, $\mathsf{S4}$, $\mathsf{KB}$, $\mathsf{KTB}$, $\mathsf{GL}$ and $\mathsf{Grz}$, or none, gives the quantified counterparts $\mathbf{QK}$, $\mathbf{QT}$, $\mathbf{QD}$, $\mathbf{QK4}$, $\mathbf{QS4}$, $\mathbf{QKB}$, $\mathbf{QKTB}$, $\mathbf{QGL}$ and $\mathbf{QGrz}$. A closed formula $\varphi$ is *$L$-satisfiable* when $\neg\varphi \notin L$. When $\Lambda$ is not closed under uniform substitution, $L$ is smaller than the normal modal logic $\Lambda$ generates; $\mathbf{Q}L$ is the same for both, since predicate substitution replaces the nullary letters.

The formulas are interpreted in Kripke models with expanding domains (Section 2.1). A predicate Kripke frame is $\langle W, R, D\rangle$ with $\langle W, R\rangle$ a Kripke frame and $D$ assigning to each world a nonempty domain so that $w R w'$ entails $D(w) \subseteq D(w')$; it has *constant domains* when $w R w'$ entails $D(w) = D(w')$, a condition on related worlds only, weaker than one domain for all worlds. A model adds an interpretation $I(w, P) \subseteq D(w)^n$ for each world and $n$-ary letter $P$. Under an assignment $g$, $\Box\varphi$ is true at $w$ iff $\varphi$ is true at every $w'$ with $w R w'$, and $\forall x\,\varphi$ is true at $w$ iff $\varphi$ is true for every $x$-variant $g'$ of $g$ with $g'(x) \in D(w)$. A formula $\varphi$ is true in a model when it is true at every world $w$ under every assignment taking the free variables of $\varphi$ into $D(w)$, and true in a frame when it is true in every model on every predicate frame over it.

The source recalls that $\mathbf{QGL}$ and $\mathbf{QGrz}$ are Kripke incomplete, and contained in the logics $\mathbf{QGL}^{sem}$ and $\mathbf{QGrz}^{sem}$ of all formulas true in every frame for $\mathbf{GL}$ (irreflexive, transitive, no infinite ascending chains) and $\mathbf{Grz}$ (the reflexive closures of such relations), and that $\mathbf{QKTB}$ is complete for reflexive symmetric frames.

## Expansion

For a fixed sublanguage, such as formulas with at most two individual variables and a single monadic predicate letter, "$L$ is undecidable in that language" means that membership in $L$ of formulas of the sublanguage is undecidable.

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Section 2.1 (syntax, predicate frames and models, $\mathbf{Q}L$, $\mathbf{QGL}^{sem}$, $\mathbf{QGrz}^{sem}$ and $L$-satisfiability).
