# Control-flow graphs with procedure summaries

In Definition 4.1 a program is a tuple $(L,\mathrm{start},\mathrm{finish},T,\mathrm{summary})$. The finite set $L$ contains both designated locations $\mathrm{start}$ and $\mathrm{finish}$; the definition does not require them to be distinct. Each transition in $T$ has the form

$$(\ell,\ x:=f(\vec e),\ \ell'), \qquad \ell,\ell'\in L.$$

The call supplies actual arguments $\vec e$ and assigns the result to $x$. The callee may change the heap but does not itself update global variables.

For each procedure name $f$ used on an edge, $\mathrm{summary}(f)$ is a set of specifications. Each gives formal parameters $\vec u$, a symbolic heap $P$ and a set $\mathcal Q$ of symbolic heaps in the procedure analysis language. Its intended meaning is the validity of the fault-avoiding triple

$$\{P\}\ f(\vec u)\ \left\{\bigvee_{Q\in\mathcal Q}Q\right\}.$$

Thus the postconditions within one specification are alternatives. Here and below an empty disjunction denotes false.

## Depends on

- [Abstraction of symbolic heaps for procedure analysis](abstraction-for-procedure-analysis.md)
- [Local actions](../abstract-separation-logic/local-actions.md)

## Proof depends on

None.

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, §4.1, pp. 38–39, including Definition 4.1 (graph, variable convention and summaries), and §4.2.1, p. 39 (interpretation of triples).
