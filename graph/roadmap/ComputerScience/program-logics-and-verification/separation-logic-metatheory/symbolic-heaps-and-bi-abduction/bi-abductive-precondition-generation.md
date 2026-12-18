# Bi-abductive generation of candidate preconditions

For a program with procedure summaries, $\mathrm{PreGen}(S)$ takes a set $S$ of symbolic heaps. It tracks triples $(\ell,p,c)$ consisting of a location, a candidate precondition and the current symbolic heap. Start with no reached triples and a worklist containing $(\mathrm{start},p,p)$ for every $p\in S$.

Remove a triple from the worklist, record it in the reached set if new, and consider each outgoing edge $x:=f(\vec e)$ to $\ell'$. Write $c=\exists\vec X.\Delta$. Try **every** specification of $f$, substituting the actual arguments for the formals in both the precondition and the set of posts. Call the results $P'$ and $\mathcal Q'$.

For this specification, $\mathrm{AbduceAndAdapt}$ works as follows:

1. Run $\mathrm{BiAbd}(\Delta,P')$ to obtain an anti-frame $M$ and a frame $F$.
2. List the free logical variables of $P',\mathcal Q'$ as $\vec Y$. Choose expressions $\vec e'$ free of $\vec Y$ such that $\Delta\ast M\vdash \vec e'=\vec Y$ componentwise.
3. Choose an anti-frame $M_0$ mentioning neither program variables nor variables in $\vec X,\vec Y$, with $\Delta\ast M_0\vdash \Delta\ast M[\vec e'/\vec Y]$.

Failure at any step gives no successor for this specification. On success, use the abstraction $a$ to form $p'=a(p\ast M_0)$. For each $Q\in\mathcal Q'$ take a fresh logical variable $Z$ and insert $(\ell',p',c')$ into the worklist, where

$$c'=a\bigl(\exists\vec X Z.\,(Q\ast F)[Z/x][x/\mathrm{ret},\vec e'/\vec Y]\bigr).$$

Here $[t/u]$ replaces $u$ by $t$; $\mathrm{ret}$ denotes the result of the call. The first substitution saves the old $x$ before the second installs the result.

Repeat until the worklist is empty. Return the $p$ for which some $(\mathrm{finish},p,c)$ was reached. An empty seed gives no candidates. These are proposals, not certificates of safety.

## Depends on

- [Control-flow graphs with procedure summaries](control-flow-graphs-with-procedure-summaries.md)
- [Abstraction of symbolic heaps for procedure analysis](abstraction-for-procedure-analysis.md)
- [Bi-abduction](bi-abduction.md)

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, §4.2.1, pp. 39–40 and Algorithm 4, p. 41 (worklist and updates), §4.2.2, p. 42 (all specifications), §4.2.3, pp. 46–48, Figure 4 (adaptation), and §4.3, pp. 50–52, Example 4.12 (unsafe candidates).
