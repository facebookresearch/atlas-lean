# Dadush–Tiwari: enumerative branching proofs serialize into Chvátal–Gomory cuts

Let $K \subseteq \mathbb{R}^n$ be a compact convex set.

- For $a \in \mathbb{Z}^n$, the **Chvátal–Gomory cut** of $K$ induced by $a$ gives $\mathrm{CG}(K, a) = \{x \in K : a \cdot x \le \lfloor \sup_{z \in K} a \cdot z \rfloor\}$.
- For a list $L = (a_1, \dots, a_N)$ of vectors in $\mathbb{Z}^n$, $\mathrm{CG}(K, L)$ is the result of applying the cuts induced by $a_1, \dots, a_N$ to $K$ one after another, in this order.
- A list $L$ with $\mathrm{CG}(K, L) = \emptyset$ is a cutting planes proof of integer infeasibility of $K$ of length $N$.

An **enumerative branching proof** of integer infeasibility for $K$ is a finite rooted tree $T$ in which every node $v$ carries a relaxation $K_v$, the root carrying $K$.
- At a node $v$ with $K_v \ne \emptyset$, the proof fixes a direction $a_v \in \mathbb{Z}^n \setminus \{0\}$ and rational bounds $l_v, u_v$ with $\{a_v \cdot x : x \in K_v\} \subseteq [l_v, u_v]$.
- $v$ has one child $v_b$ for every integer $b$ with $l_v \le b \le u_v$, carrying $K_{v_b} = \{x \in K_v : a_v \cdot x = b\}$.
- Every leaf $v$ has $K_v = \emptyset$, or an interval $[l_v, u_v]$ that contains no integer.

Once the current relaxation is empty, no further cut is needed. Write $|T|$ for the number of nodes of $T$.

**Theorem.** If $T$ is an enumerative branching proof of integer infeasibility for $K$, then there is a list $L = (a_1, \dots, a_N)$ of vectors in $\mathbb{Z}^n$ with $\mathrm{CG}(K, L) = \emptyset$ and $N \le 2|T| - 1$.

## Expansion

- *Length only.* The theorem bounds the number of cuts. It gives no bound on the bit size of the vectors $a_i$, which the lifting step can make large.
- *Rational polyhedra.* For a rational polyhedron, the source obtains a certified proof of small bit size by applying the recompilation theorem of Cook, Coullard and Turán to the output. That theorem is not reproduced here.
- *Bounds.* The source's formal definition takes rational bounds $l_v, u_v$. Its introduction allows real bounds.

## Depends on

Compact convex subsets of $\mathbb{R}^n$ and integer vectors, as defined above.

## Proof sketch

Start at the root with branching direction $a$ and push the hyperplane $a \cdot x = b$ backwards through $K$, starting from the maximum of $a \cdot x$ over $K$. A Chvátal–Gomory cut along $a$ first rounds the maximum down to an integer $b$.

The subtree of the child labelled $a \cdot x = b$ is a valid enumerative proof for the face $K \cap \{a \cdot x = b\}$. Recursively, it yields cuts that empty this face. A lifting lemma for Chvátal–Gomory cuts lifts each of them from the face to a cut on $K$ with the same effect on the face, by adding a large multiple of $a$.

Once the face is removed, the next cut along $a$ lowers $b$ by one. The process continues until $b$ drops below the minimum of $a \cdot x$ over $K$. An induction over the subtrees rooted at the children of the root bounds the number of cuts by $2|T| - 1$.

## Proof depends on

- Lifting Chvátal–Gomory cuts from a face $K \cap \{a \cdot x = b\}$ of a compact convex set to $K$, with the same number of cuts and the same effect on the face (source, Lemmas 20 and 30) (no page).

## Sources

- D. Dadush, S. Tiwari, "On the complexity of branching proofs", CCC (2020), LIPIcs 169, Art. 34, doi:10.4230/LIPIcs.CCC.2020.34:
  - Chvátal–Gomory cuts and $\mathrm{CG}(K, L)$, p. 34:4;
  - cutting planes proofs as lists of cuts and the recompilation remark, p. 34:5;
  - enumerative branching proofs, p. 34:9, and Definition 12, p. 34:13;
  - Theorem 4, p. 34:10;
  - Lemma 20, p. 34:16, and Lemma 30, p. 34:31, lifting Chvátal–Gomory cuts;
  - Algorithm 3 and Claim 31, pp. 34:31–34:33, the proof of Theorem 4.

  In arXiv:2006.04124v1, Theorem 4 is Theorem 1.4, and Lemmas 20 and 30 are Lemmas 2.14 and 4.1.
