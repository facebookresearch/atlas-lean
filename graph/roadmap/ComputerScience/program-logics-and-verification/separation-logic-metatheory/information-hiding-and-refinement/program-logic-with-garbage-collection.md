# Program logic with garbage collection

In a *garbage-collected heap semantics*, memory reclamation removes unreachable heap cells nondeterministically rather than via explicit disposal, and the matching program logic restricts specifications to *intuitionistic* separation-logic assertions that are closed under arbitrary heap extension.

For a store $s : \mathrm{Var} \to \mathrm{Val}$ and finite partial heap $h : \mathrm{Loc} \rightharpoonup \mathrm{Val}^k$, define the *reachable subheap* $\mathrm{reach}(s, h) \subseteq h$ to be the restriction of $h$ to locations reachable in zero or more pointer-dereference steps from the root addresses in $\mathrm{im}(s) \cap \mathrm{Loc}$. A *garbage-collection transition* $(s, h) \rightsquigarrow_{\mathrm{gc}} (s, h')$ is permitted whenever

$$\mathrm{reach}(s, h) \subseteq h' \subseteq h,$$

reclaiming any subset of unreachable cells while leaving all reachable addresses and contents untouched. An assertion $P$ is *intuitionistic* (monotone) if $(s, h) \models P$ and $h \subseteq h_1$ imply $(s, h_1) \models P$, equivalently $P \iff P \ast \mathrm{true}$. In the garbage-collected program logic, the rule of consequence permits dropping unreachable cells ($P \ast Q \implies P$), while allocation and mutation follow the small axioms over intuitionistic assertions without a `dispose` axiom.

## Depends on

- [Separation algebras](../abstract-separation-logic/separation-algebras.md)
- [Small axioms of separation logic](../separating-implication-and-small-axioms/small-axioms-of-separation-logic.md)

## Proof depends on

None.

## Sources

- A. McCreight, Z. Shao, C. Lin and L. Li, "A General Framework for Certifying Garbage Collectors and Their Mutators", *Proceedings of PLDI 2007*, ACM, 2007, pp. 468–479, [DOI 10.1145/1250734.1250788](https://doi.org/10.1145/1250734.1250788), Sections 2–4.
- J. C. Reynolds, "Separation Logic: A Logic for Shared Mutable Data Structures", *Proceedings of LICS 2002*, IEEE, 2002, pp. 55–74, [DOI 10.1109/LICS.2002.1029817](https://doi.org/10.1109/LICS.2002.1029817), Section 2 (Intuitionistic Assertions).
