# Bernays–Schönfinkel–Ramsey separation logic with uninterpreted locations and integer data is undecidable

Let $\mathsf{ELIA}$ extend standard linear integer arithmetic on $\mathbb Z$ by a sort $U$ with equality and no arithmetic. The interpretation of $U$ is a nonempty finite or countably infinite set with a designated location $\mathsf{nil}$. In $\mathsf{SL}(\mathsf{ELIA})_{U,U\times\mathbb Z}$, a heap is a finite partial map from $U$ to $U\times\mathbb Z$. A cell contains a pair consisting of a location and an integer, in that order. Points-to describes a singleton heap at a non-nil location; separating conjunction $*$ splits a heap into disjoint parts. The magic wand $\varphi\mathrel{-\!*}\psi$ requires that every disjoint heap satisfying $\varphi$, when joined to the current heap, yields a heap satisfying $\psi$. The symbol $\mathsf{emp}$ tests for the empty heap.

**Theorem (Reynolds, Iosif and Serban).** Satisfiability for $\exists^*\forall^*\mathsf{SL}(\mathsf{ELIA})_{U,U\times\mathbb Z}$ is undecidable. Here the input is a sentence with a finite existential block followed by a finite universal block and a quantifier-free matrix. Each variable ranges over its declared sort, and satisfiability means truth in some interpretation and finite heap.

## Proof

Write $E(u,v,d)$ for $(u\mapsto(v,d))*\top$, where $\top$ is always true, and let $A(u)$ be $u\ne\mathsf{nil}\land((u\mapsto(\mathsf{nil},0))\mathrel{-\!*}\bot)$, where $\bot$ is always false. Thus $E(u,v,d)$ reads both fields of a cell, and $A(u)$ tests for allocation at a non-nil location. Indeed, a non-nil unallocated location admits the disjoint singleton heap in the wand antecedent, whereas an allocated location does not.

Choose existential location witnesses $s,r,t,b$ and require $E(s,r,0)$, $E(r,t,1)$, and $\neg A(b)$. The following clauses are universal; $u,v,w,q$ range over $U$, and $d,e,f$ range over $\mathbb Z$:

$$
\begin{aligned}
&\forall u,v,d\;\bigl(E(u,v,d)\Rightarrow v\ne s\land(v=b\lor A(v))\bigr),\\
&\forall u,v,w,d,e\;\bigl(E(u,w,d)\land E(v,w,e)\Rightarrow u=v\bigr),\\
&\forall u,v,w,d,e\;\bigl(E(u,v,d)\land E(v,w,e)\Rightarrow d<e\bigr),\\
&\forall u,v,w,q,d,e,f\;\bigl(E(u,v,d)\land E(v,w,e)\land E(w,q,f)
\Rightarrow f-e=e-d+2\bigr).
\end{aligned}
$$

The incoming-edge clause compares pointers regardless of their integer fields; it does not require $d=e$. The increase clause uses ordinary conjunction, so it also excludes a self-loop: setting both reads to the same cell would require its label to be strictly less than itself. Applying the square-labeled heap-path lemma to the cells visible to $E$ gives a single path whose integer labels are exactly $0^2,1^2,\ldots,N^2$ for some integer $N\ge1$. Conversely, any such prefix can be represented using $N+1$ distinct non-nil allocated locations and one further unallocated endpoint, with the successor and square label stored in each cell.

Reduce solvability of a linear and squaring system over $\mathbb N=\{0,1,2,\ldots\}$. Quantify the system variables existentially as nonnegative integers and keep all the linear equations. For each squaring equation $x=y^2$, require $x$ and $x+2y+1$ to appear as labels and forbid any label strictly between them. In detail, use fresh existential location witnesses $p,q,p',q'$ for the two cells and their successors, and conjoin

$$
E(p,q,x)\land E(p',q',x+2y+1)\land
\forall u,v,z\;\bigl((x<z<x+2y+1)\Rightarrow\neg E(u,v,z)\bigr),
$$

where $u,v$ range over $U$ and $z$ over $\mathbb Z$. The witnesses for the two required labels are chosen before the universal block; absence of an intervening label is a universal check. The consecutive-square test shows that a satisfying heap gives a solution to the system. For the converse, take a solution, choose $N\ge1$ at least as large as each required index $y+1$, and build the path with labels $0^2$ through $N^2$. This yields a model of the translated sentence. After collecting witnesses and universal checks, the sentence has the required $\exists^*\forall^*$ prefix.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvability of linear and squaring systems over the naturals is undecidable](diophantine-linear-and-square-systems.md)
- [Local heap constraints force a square-labeled path](square-labeled-heap-paths.md)
- [Satisfiability of Presburger arithmetic with one finite unary predicate is undecidable](presburger-with-one-finite-unary-predicate.md)

## Sources

- Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, VMCAI 2017, [published version](https://doi.org/10.1007/978-3-319-52234-0_25). See [arXiv:1610.04707v2](https://arxiv.org/pdf/1610.04707v2), §2, pp. 4–5 for the sorted semantics and §3.4, p. 15, Theorem 5 for the integer-data construction.
