# Bernays–Schönfinkel–Ramsey separation logic with integer arithmetic is undecidable

Separation logic describes heaps with a separating conjunction and its adjoint, the magic wand. In its Bernays–Schönfinkel–Ramsey fragment, sentences with an $\exists^*\forall^*$ prefix over a quantifier-free matrix, satisfiability becomes undecidable once heap locations are integers with linear arithmetic.

**Setting (Reynolds, Iosif and Serban).** Fix a theory $T$ and two of its sorts, $\mathsf{Loc}$ (interpreted as a countable set, with a constant $\mathsf{nil}$) and $\mathsf{Data}$. Given an interpretation $\mathcal{I}$ of $T$, a *heap* is a finite partial map $h$ from $\mathsf{Loc}^{\mathcal{I}}$ to $\mathsf{Data}^{\mathcal{I}}$. Formulas of $\mathsf{SL}(T)_{\mathsf{Loc},\mathsf{Data}}$ extend first-order formulas of $T$ with $\mathsf{emp}$ (the heap is empty), points-to atoms $t \mapsto u$ (the heap is the single cell mapping $t \ne \mathsf{nil}$ to $u$), the separating conjunction $\varphi_1 * \varphi_2$ (the heap splits into two disjoint parts satisfying $\varphi_1$ and $\varphi_2$), and the magic wand $\varphi_1 \mathrel{-\!\!*} \varphi_2$ (every disjoint extension satisfying $\varphi_1$ yields a heap satisfying $\varphi_2$). A formula is satisfiable if some interpretation of $T$ and heap satisfy it. $\exists^*\forall^*\mathsf{SL}(T)_{\mathsf{Loc},\mathsf{Data}}$ consists of the sentences $\exists x_1 \dots \exists x_m \forall y_1 \dots \forall y_n\, \varphi$ with $\varphi$ quantifier-free. $\mathsf{LIA}$ is linear integer arithmetic over the sort $\mathbb{Z}$, $\mathsf{E}$ the empty theory with equality, whose signature has a sort $U$ and no function symbols, and $\mathsf{ELIA}$ the extension of $\mathsf{LIA}$ by the sort $U$ of $\mathsf{E}$ with equality over it.

**Theorem (Reynolds, Iosif and Serban).** The satisfiability problems for

$$
\exists^*\forall^*\mathsf{SL}(\mathsf{LIA})_{\mathbb{Z},\mathbb{Z}}
\qquad\text{and}\qquad
\exists^*\forall^*\mathsf{SL}(\mathsf{ELIA})_{U,\, U \times \mathbb{Z}}
$$

are undecidable.

The same paper claimed $\exists^*\forall^*\mathsf{SL}(\mathsf{E})_{U,U^k}$ to be PSPACE-complete; Echenim, Iosif and Peltier later corrected this claim and showed that fragment undecidable for $k \ge 2$ ([satisfiability of Bernays–Schönfinkel–Ramsey separation logic](satisfiability-of-bsr-separation-logic.md)).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

- Prove that a Diophantine equation $R(x_1, \dots, x_n) = 0$ has a solution in $\mathbb{N}^n$ if and only if a system of linear equations and equations $x = y^2$ has a solution in $\mathbb{N}$, the system being obtained from a degree-two encoding of $R = 0$ by replacing each equation $x = yz$ with $2x + t_y + t_z = t_{y+z}$, $t_y = y^2$, $t_z = z^2$ and $t_{y+z} = (y + z)^2$ in fresh variables (stated without proof in Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, proof of Theorem 3, p. 13).
- Prove that if a finite set $\{p_0 < p_1 < \dots < p_N\}$ of integers contains $0$ and $1$ and every three consecutive elements $x < y < z$ satisfy $z - y = y - x + 2$, then $p_i = i^2$ for $i = 0, \dots, N$ (stated without proof in Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, proof of Theorem 3, p. 13).
- Prove that natural numbers $x$ and $y$ satisfy $x = y^2$ if and only if some finite set of consecutive perfect squares starting at $0$ contains $x$ and $x + 2y + 1$ and no integer strictly between them (Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, Fact 2, p. 13).
- Prove that satisfiability is undecidable for conjunctions of an $\exists^*\forall^*$ and a $\forall^*\exists^*$ formula of linear integer arithmetic with one monadic predicate symbol interpreted over finite sets of integers (Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, Theorem 3, pp. 12–14).
- Prove that, with locations and data the nonnegative integers, an $\exists^*\forall^*\mathsf{SL}(\mathsf{LIA})_{\mathbb{Z},\mathbb{Z}}$ sentence holds exactly in the heaps whose allocated cells form a single acyclic list with increasing addresses through $0, 1, 4, \dots, m^2$ (stated without proof in Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, §3.4, p. 14).
- Prove that the reduction of Theorem 3 with that sentence in place of the consecutive-squares constraint, and with "$x$ and $x + 2y + 1$ are allocated and no location strictly between them is" in place of the encoding of $x = y^2$, reduces solvability of Diophantine equations in $\mathbb{N}$ to satisfiability of $\exists^*\forall^*\mathsf{SL}(\mathsf{LIA})_{\mathbb{Z},\mathbb{Z}}$ (stated without proof in Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, proof of Theorem 4, p. 15).
- Prove that the same reduction, with predecessor counts, acyclicity and the consecutive-squares constraint expressed through the integer data fields, reduces solvability of Diophantine equations to satisfiability of $\exists^*\forall^*\mathsf{SL}(\mathsf{ELIA})_{U,\, U \times \mathbb{Z}}$ (stated without proof in Reynolds, Iosif and Serban, 2017, arXiv:1610.04707v2, proof of Theorem 5, p. 15).

## Sources

- Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, Verification, Model Checking, and Abstract Interpretation (VMCAI 2017), Lecture Notes in Computer Science 10145, Springer, 2017, pp. 462–482, https://doi.org/10.1007/978-3-319-52234-0_25; the section on integer locations with linear arithmetic (the undecidability theorems for $\exists^*\forall^*\mathsf{SL}(\mathsf{LIA})_{\mathbb{Z},\mathbb{Z}}$ and $\exists^*\forall^*\mathsf{SL}(\mathsf{ELIA})_{U,U \times \mathbb{Z}}$, Theorems 4 and 5), read in arXiv:1610.04707v2.
- Mnacho Echenim, Radu Iosif and Nicolas Peltier, *The Bernays-Schönfinkel-Ramsey Class of Separation Logic on Arbitrary Domains*, FoSSaCS 2019, Lecture Notes in Computer Science 11425, Springer, 2019, pp. 242–259, https://doi.org/10.1007/978-3-030-17127-8_14, for the correction of the PSPACE claim, read in arXiv:1802.00195v2.
