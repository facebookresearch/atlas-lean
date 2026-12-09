# Inverse-role constraints for multiplying concept cardinalities

Let $A,B,C$ be concept names and let $r,s$ be two auxiliary role names.
In $\mathcal{ALCISCC}^{++}$ with inverse roles enabled, the multiplication
constraints of Baader, Bednarczyk and Rudolph are the inclusions and
equivalences

$$
\begin{aligned}
 A &\equiv \exists r.\top, & B &\equiv \exists r^-.\top,\\
 A &\sqsubseteq \mathrm{sat}(B=r), & B &\sqsubseteq \mathrm{sat}(A=r^-),\\
 \top &\sqsubseteq \mathrm{sat}(|r|=|s|), & C &\equiv \exists s^-.\top,\\
 \top &\sqsubseteq \mathrm{sat}(|s^-|\leq 1). &&
\end{aligned}
$$

Here $\top$ abbreviates $A\sqcup\neg A$ and $\exists t.\top$ abbreviates
$\mathrm{sat}(0<|t|)$ for a role term $t$, including an inverse. The last
constraint uses $|s^-|\leq 1$ for $|s^-|<2$. Each $\mathrm{sat}$ takes one atomic
constraint. As usual, an inclusion requires containment of extensions in the
interpretation, and a concept equivalence requires equality of extensions.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Role terms](role-term.md)
- [Set terms](set-term.md)
- [Presburger terms](integer-term.md)
- [Atomic QFBAPA constraints](constraint.md)
- [QFBAPA formulas](formula.md)
- [Extended concepts](extended-concept.md)
- [Semantics](semantics.md)

## Proof depends on

None.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints", in *ECAI 2020*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, pp. 616–623, <https://doi.org/10.3233/FAIA200146> ([published proceedings PDF](https://ddll.inf.tu-dresden.de/w/images/1/16/FAIA-325-FAIA200146.pdf)): the inclusions and equivalences in §5, Example 8, p. 620; inverse roles in the preceding paragraph; concept inclusions and existential restrictions on p. 616; atomic constraints, $\top$ and the interpretation of $\mathrm{sat}$ in §2, Definition 1 and the preceding paragraph, p. 617.
