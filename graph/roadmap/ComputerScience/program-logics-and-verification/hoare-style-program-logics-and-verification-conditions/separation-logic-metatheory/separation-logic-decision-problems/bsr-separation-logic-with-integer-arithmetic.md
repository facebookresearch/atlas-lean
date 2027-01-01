# Bernays–Schönfinkel–Ramsey separation logic with integer arithmetic is undecidable

Let $\mathsf{LIA}$ be linear integer arithmetic over the standard integers $\mathbb Z$, with equality, order, addition, and constants $0$ and $1$. In $\mathsf{SL}(\mathsf{LIA})_{\mathbb Z,\mathbb Z}$, both locations and stored values are integers. A heap $h$ is a finite partial map from locations to stored values. The atom $\mathsf{emp}$ holds on the empty heap, and $u\mapsto v$ holds on the singleton heap sending $u$ to $v$, provided $u\ne\mathsf{nil}$, where $\mathsf{nil}$ is the designated location constant. The separating conjunction $\varphi*\psi$ splits the heap into disjoint parts satisfying $\varphi$ and $\psi$, respectively. The magic wand $\varphi\mathrel{-\!*}\psi$ holds when every disjoint heap satisfying $\varphi$ yields, on union with the current heap, a heap satisfying $\psi$. Pure arithmetic is evaluated in $\mathbb Z$ independently of the heap.

A Bernays–Schönfinkel–Ramsey sentence has the form $\exists\bar x\,\forall\bar y\,\varphi$, where both tuples are finite, possibly empty, and $\varphi$ is a quantifier-free separation-logic formula. All quantified variables range over $\mathbb Z$. Satisfiability means truth for some interpretation of the designated constant and some finite heap.

**Theorem (Reynolds, Iosif and Serban).** Satisfiability for $\exists^*\forall^*\mathsf{SL}(\mathsf{LIA})_{\mathbb Z,\mathbb Z}$ is undecidable.

## Proof

Reduce solvability of a finite system of linear and squaring equations over $\mathbb N=\{0,1,2,\ldots\}$. The system variables become existentially quantified integers constrained to be nonnegative. Write $E(u,v)$ for $(u\mapsto v)*\top$, where $\top$ is always true, and write $A(u)$ for $u\ne\mathsf{nil}\land((u\mapsto 0)\mathrel{-\!*}\bot)$, where $\bot$ is always false. Then $E$ reads a cell of the current heap, and $A$ tests whether a non-nil location is allocated: at an unallocated non-nil location the singleton heap is a disjoint extension, so the wand to $\bot$ fails.

Choose existential integer witnesses $a,b$ and require $a>\mathsf{nil}$, $E(a,a+1)$, $A(a+1)$, and $\neg A(b)$. The shift by $a$ lets the square addresses avoid the designated nil value. Impose the following universal clauses, whose variables range over $\mathbb Z$:

$$
\begin{aligned}
&\forall u,v\;\bigl(E(u,v)\Rightarrow v\ne a\land(v=b\lor A(v))\land u<v\bigr),\\
&\forall u,v,w\;\bigl(E(u,w)\land E(v,w)\Rightarrow u=v\bigr),\\
&\forall u,v,w\;\bigl(E(u,v)\land E(v,w)\Rightarrow w-v=v-u+2\bigr).
\end{aligned}
$$

Subtraction in a linear equality is shorthand for moving terms across the equality. Apply the square-labeled heap-path lemma to the cells visible to $E$, with head $a$, unallocated endpoint $b$, and label $u-a$ at location $u$. Its hypotheses hold by the displayed clauses. Thus $A$ holds exactly at the addresses $a+i^2$ for $0\le i\le N$ for some integer $N\ge1$. Conversely, every such finite list can be realized by pointing each address $a+i^2$ to $a+(i+1)^2$, including the last address, whose successor $b=a+(N+1)^2$ is left unallocated.

Keep the linear equations and replace each square equation $x=y^2$ with the consecutive-square test from the finite unary predicate construction, using $A(a+z)$ for membership of the integer $z$ in the square prefix:

$$
A(a+x)\land A(a+x+2y+1)\land
\forall z\;\bigl(x<z<x+2y+1\Rightarrow\neg A(a+z)\bigr).
$$

If this test holds, the two specified members are consecutive squares after subtracting $a$; their gap $2y+1$ determines the first square as $y^2$. Conversely, for any solution of the system choose $N\ge1$ large enough that every index $y+1$ in these tests is at most $N$. The resulting heap realizes every test. Thus the reduction preserves satisfiability in both directions. All membership tests are quantifier-free and the only quantifiers after the initial witnesses are universal, so the resulting sentence is in the claimed fragment.

## Remarks

A separate theorem gives undecidability with [uninterpreted locations and integer data](bsr-separation-logic-with-integer-data.md). The [equality-only undecidability result](satisfiability-of-bsr-separation-logic.md) does not use integer arithmetic.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvability of linear and squaring systems over the naturals is undecidable](diophantine-linear-and-square-systems.md)
- [Local heap constraints force a square-labeled path](square-labeled-heap-paths.md)
- [Satisfiability of Presburger arithmetic with one finite unary predicate is undecidable](presburger-with-one-finite-unary-predicate.md)

## Sources

- Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, VMCAI 2017, [published version](https://doi.org/10.1007/978-3-319-52234-0_25). In [arXiv:1610.04707v2](https://arxiv.org/pdf/1610.04707v2), §2, pp. 4–5 defines the semantics and fragment; §3.4, pp. 14–15 gives the heap construction and Theorem 4.
