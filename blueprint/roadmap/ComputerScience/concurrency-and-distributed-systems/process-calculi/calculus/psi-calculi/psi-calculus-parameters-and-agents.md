# Psi-calculi: parameters, requisites, frames and agents

Psi-calculi are a family of process calculi, not a single calculus.

Each psi-calculus is obtained by choosing three nominal datatypes (data terms, conditions and assertions) and four operators relating them; the agents then send and receive arbitrary terms over channels that are themselves terms, test conditions, and contribute assertions to their environment. The ordinary π-calculus can be represented as one instance, obtained by very degenerate choices.

**Nominal datatypes.** Fix a countably infinite set $\mathcal{N}$ of names. A *nominal set* is a set with name-swapping actions $(a\ b)\cdot X$ ([transpositions](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/swap.md)); the *support* $\mathrm{n}(X)$ is the set of names that swappings can affect ([support](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/supp.md), [supporting sets](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/supports.md)), and $a\#X$ ("$a$ is fresh for $X$") means $a\notin\mathrm{n}(X)$ ([freshness](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/fresh.md)). Every element must have finite support. A function is *equivariant* if it commutes with all swappings ([equivariance](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/is-equivariant.md)), and a *nominal datatype* is a nominal set with a set of equivariant functions. Substitutions $X[\tilde a:=\tilde Y]$ (for a duplicate-free sequence $\tilde a$ and an equally long sequence $\tilde Y$) are only required to be equivariant and to satisfy two laws: (1) if $\tilde a\subseteq\mathrm{n}(X)$ and $b\in\mathrm{n}(\tilde Y)$ then $b\in\mathrm{n}(X[\tilde a:=\tilde Y])$; (2) if $\tilde b\#X,\tilde a$ then $X[\tilde a:=\tilde Y]=((\tilde b\ \tilde a)\cdot X)[\tilde b:=\tilde Y]$.

**Parameters.** A psi-calculus consists of nominal datatypes $\mathbf{T}$ (terms $M,N$), $\mathbf{C}$ (conditions $\varphi$) and $\mathbf{A}$ (assertions $\Psi$), with substitution of terms for names on all three, and equivariant operators

- channel equivalence $\dot\leftrightarrow:\mathbf{T}\times\mathbf{T}\to\mathbf{C}$,
- composition $\otimes:\mathbf{A}\times\mathbf{A}\to\mathbf{A}$ and unit $\mathbf{1}\in\mathbf{A}$,
- entailment $\vdash\ \subseteq\mathbf{A}\times\mathbf{C}$.

Assertions are *equivalent*, $\Psi\simeq\Psi'$, if they entail the same conditions. The parameters are *valid* if channel equivalence is symmetric and transitive under every $\Psi$ ($\Psi\vdash M\dot\leftrightarrow N\Rightarrow\Psi\vdash N\dot\leftrightarrow M$; $\Psi\vdash M\dot\leftrightarrow N$ and $\Psi\vdash N\dot\leftrightarrow L$ imply $\Psi\vdash M\dot\leftrightarrow L$), $\otimes$ is compositional ($\Psi\simeq\Psi'\Rightarrow\Psi\otimes\Psi''\simeq\Psi'\otimes\Psi''$), and equivalence classes of assertions form an abelian monoid with unit $\mathbf{1}$. Channel equivalence need not be reflexive, and neither weakening nor idempotence of $\otimes$ is required.

**Frames.** A frame $(\nu\tilde b)\Psi$ is an assertion with names $\tilde b$ bound in it, up to alpha-equivalence; $(\nu\tilde b_1)\Psi_1\otimes(\nu\tilde b_2)\Psi_2=(\nu\tilde b_1\tilde b_2)(\Psi_1\otimes\Psi_2)$ when $\tilde b_1\#\tilde b_2,\Psi_2$ and $\tilde b_2\#\tilde b_1,\Psi_1$. A frame $F$ entails $\varphi$ if some alpha-variant $(\nu\tilde b)\Psi$ of $F$ has $\tilde b\#\varphi$ and $\Psi\vdash\varphi$, and frames are equivalent if they entail the same conditions. Unlike assertions, frames need not be compositional.

**Agents.** Agents are
$\mathbf{0}$, output $\overline{M}N.P$, input $\underline{M}(\lambda\tilde x)N.P$, $\mathbf{case}\ \varphi_1:P_1\ [\!]\cdots[\!]\ \varphi_n:P_n$, restriction $(\nu a)P$, parallel $P\mid Q$, replication $!P$ and assertion $(\!|\Psi|\!)$,
where in the input $\tilde x\subseteq\mathrm{n}(N)$ is duplicate-free and binds into $N$ and $P$, $(\nu a)$ binds $a$, agents are identified up to alpha-equivalence, and neither a replicated agent nor a branch of a case may contain an unguarded assertion (one not under an input or output prefix). The input pattern $(\lambda\tilde x)N$ matches every instance of $N$ obtained by substituting for $\tilde x$.

**Frame of an agent.** $\mathcal{F}(P)$ collects the unguarded assertions with their binders: $\mathcal{F}((\!|\Psi|\!))=\Psi$, $\mathcal{F}(P\mid Q)=\mathcal{F}(P)\otimes\mathcal{F}(Q)$, $\mathcal{F}((\nu b)P)=(\nu b)\mathcal{F}(P)$, and $\mathcal{F}$ is $\mathbf{1}$ on $\mathbf{0}$, prefixes, case and replication.

**Example.** Take terms built from a signature, conditions and assertions to be first-order formulas with equality over them, entailment logical implication, $\otimes$ conjunction and $\mathbf{1}$ the formula true. If $\Psi$ is $C=\mathrm{enc}(M,k)$, the frame $(\nu k)\Psi$ hides the key: it does not entail $C=\mathrm{enc}(M,k)$, but if conditions may contain quantifiers it entails $\exists k.\,C=\mathrm{enc}(M,k)$.

## Depends on

- [Nominal set](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/nominal-set.md)
- [Transposition of two atoms](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/swap.md)
- [Supporting set of atoms for an element](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/supports.md)
- [Least finite support of an element](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/supp.md)
- [Freshness of an atom for an element](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/fresh.md)
- [Equivariant elements of a nominal set](../../../../programming-languages/abstract-machines-and-rewriting/nominal-sets/is-equivariant.md)

## Proof depends on

None.

## Expansion

The nominal-set notions this page restates (transpositions, support, freshness, equivariance) have their own pages, linked above. What the node still needs are separate pages for nominal datatypes with the two substitution laws, for the parameters with the validity requisites, for frames with their entailment and equivalence, and for agents with their frames, each listed as a statement prerequisite here.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", *Logical Methods in Computer Science* 7(1:11) (2011), 1–44, doi:[10.2168/LMCS-7(1:11)2011](https://doi.org/10.2168/LMCS-7(1:11)2011), §2.1 (nominal sets, support, freshness, equivariance, nominal datatypes, the two substitution laws), §2.2, Definitions 2.1–2.3 (parameters, assertion equivalence, requisites; non-reflexive channel equivalence; no weakening or idempotence), §2.3, Definitions 2.4–2.5 (frames, frame composition and its freshness conditions, p. 6; their entailment and equivalence; failure of compositionality for frames; the encryption example), §2.4, Definition 2.6 (agents, guardedness conditions, patterns), §2.5, Definition 2.7 (frame of an agent).
