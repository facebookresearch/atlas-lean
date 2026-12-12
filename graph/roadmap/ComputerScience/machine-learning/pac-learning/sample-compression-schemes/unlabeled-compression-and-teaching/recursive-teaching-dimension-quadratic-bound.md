# Quadratic upper bound on the recursive teaching dimension

Every finite concept class of VC dimension $d$ has recursive teaching dimension $O(d^2)$, an exponential improvement over the earlier $O(d\,2^d)$ bound toward the conjectured linear bound.

Let $X$ be finite and $C \subseteq \{0,1\}^X$ nonempty. For $c \in C' \subseteq C$, the teaching dimension $\operatorname{TD}(c, C')$ is the least size of $T \subseteq X$ such that $c$ is the only concept of $C'$ agreeing with $c$ on $T$, and $\operatorname{TD}_{\min}(C') = \min_{c \in C'}\operatorname{TD}(c, C')$. The recursive teaching sequence is $C_0 = C$ and $C_{j+1} = C_j \setminus \{c \in C_j : \operatorname{TD}(c, C_j) = \operatorname{TD}_{\min}(C_j)\}$ until the class is empty, and the recursive teaching dimension is

$$
\operatorname{RTD}(C) = \max_{j :\, C_j \ne \emptyset} \operatorname{TD}_{\min}(C_j) .
$$

**Theorem (Hu-Wu-Li-Wang).** There is an absolute constant $K$ such that every finite concept class $C$ of VC dimension $d \ge 1$ satisfies

$$
\operatorname{RTD}(C) \le K d^{2} .
$$

This improves the previous bound $\operatorname{RTD}(C) = O(d\,2^{d})$, while whether $\operatorname{RTD}(C) = O(d)$ remains open.

## Expansion

It suffices to show that every finite class of VC dimension $d$ contains a concept with teaching dimension $O(d^2)$, since subclasses have VC dimension at most $d$ and the recursive sequence then only removes such concepts. The proof analyzes a carefully chosen concept and a teaching set built from the class's restriction to the points where few concepts disagree, using a counting argument over the one-inclusion structure and the Sauer-Shelah bound to show that a quadratic number of points suffices. A good expansion adds pages for recursive teaching plans and the existence lemma for a concept of small teaching dimension.

## Depends on

- [Goldman-Kearns bounds on the teaching dimension](teaching-dimension-bounds.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Goldman-Kearns bounds on the teaching dimension](teaching-dimension-bounds.md)
- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Sources

- Lunjia Hu, Ruihan Wu, Tianhong Li, Liwei Wang, *Quadratic upper bound for recursive teaching dimension of finite VC classes*, Proceedings of the 30th Conference on Learning Theory, PMLR 65 (2017), main theorem (quadratic upper bound), Sections 3-4. [https://proceedings.mlr.press/v65/hu17a.html](https://proceedings.mlr.press/v65/hu17a.html)
