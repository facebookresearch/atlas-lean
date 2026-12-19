# Satisfiability of data-free nfer specifications is undecidable

Nfer rules build labelled intervals from timestamped events. The question is whether *some* input trace can produce an interval with a prescribed label.

**Instances.** An instance $(D,\Sigma',\eta_T)$ consists of a finite list $D$ of data-free nfer rules, a finite list $\Sigma'$ of allowed input identifiers and a target identifier $\eta_T$. Identifiers are natural numbers. Only membership in $\Sigma'$ matters, not order or repetitions. The event alphabet can be taken to be the set of entries of $\Sigma'$ and the interval alphabet to be all identifiers mentioned in the triple. Both are finite.

An event $(\eta,t)$ has identifier $\eta$ and timestamp $t\in\mathbb N$. A trace is a finite sequence of events in nondecreasing timestamp order. An interval $(\eta,s,e)$ has identifier $\eta$ and endpoints $s\le e$ in $\mathbb N$. A pool is a set of intervals. The initial pool of a trace contains exactly the intervals $(\eta,t,t)$ for its events $(\eta,t)$.

**Rules.** An inclusive rule $\eta\leftarrow\eta_1\oplus\eta_2$ uses two intervals $(\eta_1,s_1,e_1)$ and $(\eta_2,s_2,e_2)$ in the pool, not necessarily distinct. It adds $(\eta,s,e)$ according to the following tests and endpoints:

- $\mathsf{before}$: if $e_1<s_2$, take $(s,e)=(s_1,e_2)$.
- $\mathsf{meet}$: if $e_1=s_2$, take $(s,e)=(s_1,e_2)$.
- $\mathsf{during}$: if $s_2\le s_1$ and $e_1\le e_2$, take $(s,e)=(s_2,e_2)$.
- $\mathsf{coincide}$: if $(s_1,e_1)=(s_2,e_2)$, take $(s,e)=(s_1,e_1)$.
- $\mathsf{start}$: if $s_1=s_2$, take $(s,e)=(s_1,\max(e_1,e_2))$.
- $\mathsf{finish}$: if $e_1=e_2$, take $(s,e)=(\min(s_1,s_2),e_1)$.
- $\mathsf{overlap}$: if $s_1<e_2$ and $s_2<e_1$, take $(s,e)=(\min(s_1,s_2),\max(e_1,e_2))$.
- $\mathsf{slice}$: under the same test as $\mathsf{overlap}$, take $(s,e)=(\max(s_1,s_2),\min(e_1,e_2))$.

An exclusive rule $\eta\leftarrow\eta_1\;\mathsf{unless}\;\ominus\;\eta_2$ copies a pool interval $(\eta_1,s_1,e_1)$ as $(\eta,s_1,e_1)$ unless a distinct pool interval $(\eta_2,s_2,e_2)$ passes the test $\ominus$. The tests are $\mathsf{after}$ ($s_1>e_2$), $\mathsf{follow}$ ($s_1=e_2$) and $\mathsf{contain}$ ($s_1\le s_2$ and $e_2\le e_1$).

**Evaluation.** The dependency graph has a vertex for each rule position in $D$. It has an edge $j\to k$ exactly when the output identifier of rule $j$ occurs on the right-hand side of rule $k$. A specification is *well formed* if no exclusive rule lies on a directed cycle, including a self-loop. An evaluation order lists the strongly connected components in topological order and the positions within each component in any order. Starting from the initial pool, process each component by repeated passes through its rules. Each rule adds all its outputs to the current pool. The result for a component is the union of all iterates, including its starting pool. This becomes the starting pool for the next component.

Call the triple *satisfiable* if there exists a nonempty trace using only identifiers in $\Sigma'$ such that **for every evaluation order** the final pool contains some interval labelled $\eta_T$. An empty input list allows no such trace. The target may itself be an input identifier, and $D$ may be empty.

**Encoding.** Use the following primitive recursive coding by natural numbers. A number codes itself. Pair codes $a,b$ by $P(a,b)=b^2+a$ if $a<b$, and $P(a,b)=a^2+a+b$ otherwise. Nest tuples to the right. The empty list has code $0$; a list with head code $a$ and tail code $b$ has code $1+P(a,b)$. Number each family of tests from zero in the order above. For a rule with test number $k$, let $c$ be the code of $(\eta,\eta_1,k,\eta_2)$. Use $2c$ for an inclusive rule and $2c+1$ for an exclusive rule. Write machine inputs and outputs in binary, least significant bit first, with the empty word for zero.

**Theorem (Kauffman, Larsen and Zimmermann).** No multi-stack Turing machine computes a total function $f:\mathbb N\to\mathbb N$ such that for every well-formed $D$, every input list $\Sigma'$ and every target $\eta_T$,

$$f(\mathrm{code}(D,\Sigma',\eta_T))=1\quad\Longleftrightarrow\quad (D,\Sigma',\eta_T)\text{ is satisfiable}.$$

No answer is prescribed on numbers that do not encode a triple or on triples with an ill-formed specification.

## Proof sketch

The proof reduces nonemptiness of the intersection of two context-free languages. Exclusive rules first discard events whose timestamps are shared with differently named events and then cut the trace into minimal contiguous intervals labeled by their starting events, so that the remaining intervals spell a word in order. For grammars in Chomsky normal form, recursive inclusive rules then label an interval by each nonterminal that derives the corresponding factor of that word, and a final rule produces a target interval when the start symbols of two grammars $G_1$ and $G_2$ label the same interval. So the specification is satisfiable exactly when $L(G_1) \cap L(G_2)$ is nonempty.

## Remarks

The source's claims beyond the statement above. Kauffman, Larsen and Zimmermann state that satisfiability is decidable in polynomial time for specifications with only inclusive rules (arXiv:2407.03155v4, §3.2, Theorem 2, p. 9). For specifications without cycles, they state that it is decidable and NExpTime-hard (§3.3, Theorems 3 and 4, pp. 12–13). The arXiv version describes itself as a revised and extended version of their RV 2024 paper with improved results on cycle-free specifications (§1, p. 3).

## Informally uses

- [PCP many-one reduces to nonemptiness of the intersection of two context-free languages](../../../TheoryOfComputation/undecidable-problems/intersection-problem-for-context-free-languages/many-one-reducible-pcp-inter.md)
- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Chomsky normal form theorem](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/exists-chomsky-normal-form.md)

## Sources

- Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free Nfer*, [arXiv:2407.03155v4](https://arxiv.org/abs/2407.03155v4) (2026, CC BY 4.0): §2 and Tables 1–2 for syntax and semantics, §3 (p. 5) for the problem, §3.1 (Theorem 1, pp. 6–9) for undecidability and the reduction, §3.2 (Theorem 2) and §3.3 (Theorems 3–4) for the remarks. The coding and the requirement of agreement on well-formed inputs are the conventions used here.
- The same authors, *The Complexity of Data-Free Nfer*, [Runtime Verification (RV 2024)](https://doi.org/10.1007/978-3-031-74234-7_11), Lecture Notes in Computer Science 15191, Springer, 2024, pp. 174–191, syntax and semantics and Theorems 1–3 (not read; unverified).
