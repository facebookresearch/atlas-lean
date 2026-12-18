# Concretization of procedure summaries

Write $A$ for the symbolic heaps of the procedure analysis, $S$ for stacks and $H$ for heaps. A concrete procedure takes a stack of parameter values and an initial heap to a set of possible final heaps or to $\top$ (possible memory fault). The concrete and abstract domains are

$$\begin{aligned}
\mathrm{ConcreteProcs}&=S\to H\to\mathcal P(H)^\top,\\
\mathrm{Specs}&=A\times\mathcal P(A),\\
\mathrm{AbstractProcs}&=\mathcal P(\mathrm{Specs}).
\end{aligned}$$

In §4.4 the concrete meaning of a graph with summaries is assumed to come from sequential execution, interpreting each edge by the greatest transformer satisfying its triples. For the underlying semantics of a single triple, see [The best local action of a specification](../abstract-separation-logic/best-local-action.md); for meets see [Local actions form a complete lattice](../abstract-separation-logic/local-actions-form-a-complete-lattice.md). The following map instead starts from a summary, without executing the graph.

Order sets by inclusion, with $\top$ strictly above all sets, and functions pointwise. Write $\bigwedge$ for meet in these orders. A summary $D\in\mathrm{AbstractProcs}$ denotes the meet of the meanings of its specifications:

$$\gamma(D)=\bigwedge_{d\in D}\mu(d).$$

For $d=(p,\mathcal Q)\in\mathrm{Specs}$ put $B=\bigcup_{q\in\mathcal Q}I(q)$, the union of the postconditions' sets of satisfying states. Fix $s\in S$ and $h\in H$. For each valuation $v$ of all logical variables let $s_v$ agree with $s$ on program variables and with $v$ on logical variables. Then

$$\mu(d)(s)(h)=\bigwedge_v\operatorname{proj}\!\left(
\bigwedge\left\{ B\ast\{(s_v,h_1)\} : h=h_0\uplus h_1,\ (s_v,h_0)\in I(p)\right\}\right).$$

Here $\uplus$ requires disjoint domains. The separating conjunction keeps the same stack in both factors and adds the untouched heap $h_1$ to the post-state. Projection forgets the stack and sends $\top$ to $\top$. It comes **after** the meet over heap splits and **before** the meet over valuations. The latter quantifies logical variables universally outside the triple.

An empty meet is $\top$: this applies to a valuation with no matching split, and $\gamma(\varnothing)$ is the constant fault bound. In contrast, an empty set of postconditions gives $B=\varnothing$.

## Depends on

- [Abstraction of symbolic heaps for procedure analysis](abstraction-for-procedure-analysis.md)
- [Control-flow graphs with procedure summaries](control-flow-graphs-with-procedure-summaries.md)
- [Local actions](../abstract-separation-logic/local-actions.md)

## Proof depends on

None.

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, §3.1.2, pp. 14–15 (assertion semantics), and §4.4, pp. 54–55 (procedure domains, $\mu$, $\gamma$, the empty summary and the assumption before Theorem 4.14).
- C. Calcagno, P. W. O'Hearn and H. Yang, [*Local Action and Abstract Separation Logic*](https://www.cs.ox.ac.uk/people/hongseok.yang/paper/asl-short.pdf), authors' copy of the LICS 2007 paper, §3, p. 4, Lemma 9, Definition 10 and Lemma 11 (meets and best local action).
