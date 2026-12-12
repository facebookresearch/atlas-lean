# The π-calculus can be represented as the psi-calculus Pi, and the bisimilarities agree

Psi-calculi generalize the π-calculus in three directions at once: channels and messages may be arbitrary terms, inputs may match patterns, and agents may carry assertions that decide conditions.

Choosing names as the only terms, a single trivial assertion and equality tests as conditions collapses all three, and the π-calculus can be represented in what remains, with its early semantics and strong early bisimilarity.

**The instance Pi.** Take $\mathbf{T}=\mathcal{N}$; $\mathbf{C}=\{a=b : a,b\in\mathcal{N}\}$; $\mathbf{A}=\{\mathbf{1}\}$; $\dot\leftrightarrow$ is $=$; $\otimes$ always returns $\mathbf{1}$; and $\vdash=\{(\mathbf{1},a=a) : a\in\mathcal{N}\}$, with capture-avoiding substitution of names for names.

**The π-calculus considered.** Its agents are built from $\mathbf{0}$, output $\overline{a}b.P$, input $a(x).P$, parallel composition $P\mid Q$, replication $!P$, restriction $(\nu a)P$, match $[a=b]P$ and choice $P+Q$: replication instead of recursion, and no mismatch. Its transitions $P\xrightarrow{\alpha}_\pi P'$ are given by the early labelled semantics, with no rule for structural congruence, and $\dot\sim_\pi$ is strong early bisimilarity. The *encoding* $[\![\cdot]\!]_{\mathrm{Pi}}$ of agents is:

- $[\![\mathbf{0}]\!]_{\mathrm{Pi}}=\mathbf{0}$
- $[\![\overline{a}b.P]\!]_{\mathrm{Pi}}=\overline{a}b.[\![P]\!]_{\mathrm{Pi}}$
- $[\![a(x).P]\!]_{\mathrm{Pi}}=\underline{a}(\lambda x)x.[\![P]\!]_{\mathrm{Pi}}$
- $[\![P\mid Q]\!]_{\mathrm{Pi}}=[\![P]\!]_{\mathrm{Pi}}\mid[\![Q]\!]_{\mathrm{Pi}}$
- $[\![!P]\!]_{\mathrm{Pi}}=![\![P]\!]_{\mathrm{Pi}}$
- $[\![(\nu a)P]\!]_{\mathrm{Pi}}=(\nu a)[\![P]\!]_{\mathrm{Pi}}$
- $[\![[a=b]P]\!]_{\mathrm{Pi}}=\mathbf{case}\ a=b:[\![P]\!]_{\mathrm{Pi}}$
- $[\![P+Q]\!]_{\mathrm{Pi}}=(\nu a)(\mathbf{case}\ a=a:[\![P]\!]_{\mathrm{Pi}}\ [\!]\ a=a:[\![Q]\!]_{\mathrm{Pi}})$ with $a\#P,Q$

and of actions $[\![\overline{a}b]\!]_{\mathrm{Pi}}=\overline{a}b$, $[\![\overline{a}(\nu b)b]\!]_{\mathrm{Pi}}=\overline{a}(\nu b)b$, $[\![ab]\!]_{\mathrm{Pi}}=\underline{a}\,b$ and $[\![\tau]\!]_{\mathrm{Pi}}=\tau$.

**Theorem (Bengtson et al., Theorem 5.4).** For π-calculus agents $P,Q$ in the full grammar above, including choice and replication, $P\mathbin{\dot\sim_\pi} Q$ if and only if $[\![P]\!]_{\mathrm{Pi}}\mathbin{\dot\sim}[\![Q]\!]_{\mathrm{Pi}}$. Thus the encoding both preserves and reflects strong early bisimilarity. This is an equivalence of behaviours, not a claim that each transition produces the same syntactic derivative on the two sides.

**Why the distinction matters.** Let $P=\overline{a}b.\mathbf{0}+\overline{c}d.\mathbf{0}$. Its first branch can output $b$ on $a$ and leave $\mathbf{0}$. In the encoding, both guards test $e=e$ for a fresh name $e$. The same output follows by Out, Case and Scope, but it leaves $(\nu e)\mathbf{0}$. Renaming a bound name cannot turn that syntax into $\mathbf{0}$; the two agents are nevertheless bisimilar by the structural law $(\nu e)\mathbf{0}\sim\mathbf{0}$ (Theorem 5.8). The structural laws describe bisimilarity, not equality of syntax. In particular, the theorem makes no assertion about the exact shape of the derivatives of replicated agents.

**What is not ordinary π.** Other instances go beyond the π-calculus while staying within the same theory of bisimilarity: adding tuple terms gives the polyadic π-calculus, with polyadic input as pattern matching against a tuple; letting tuples of names act as channels, with $\vdash=\{(\mathbf{1},M\dot\leftrightarrow M)\}$, gives the π-calculus with polyadic synchronization; lambda terms as data give a form of higher-order communication; and first-order logic as assertions and conditions gives agents that declare and scope facts, such as hidden encryption keys.

## Depends on

- [Psi-calculi: parameters, requisites, frames and agents](psi-calculus-parameters-and-agents.md)
- [Labelled transition semantics of psi-calculus agents](labelled-transitions-of-psi-calculus-agents.md)
- [Strong bisimilarity in psi-calculi: congruence and structural laws](strong-bisimilarity-in-psi-calculi-is-a-congruence.md)

## Proof depends on

- [Psi-calculi: parameters, requisites, frames and agents](psi-calculus-parameters-and-agents.md)
- [Labelled transition semantics of psi-calculus agents](labelled-transitions-of-psi-calculus-agents.md)
- [Strong bisimilarity in psi-calculi: congruence and structural laws](strong-bisimilarity-in-psi-calculi-is-a-congruence.md)

## Expansion

In the worked choice example, the Pi derivative and the encoding of the π derivative both have frames equivalent to the unit assertion, and neither can step. The simulation clause for this pair is therefore vacuous. This checks the example, not arbitrary agents.

The statement uses the π-calculus fixed above (replication instead of recursion, no mismatch, the early labelled semantics without structural congruence) with strong early bisimilarity. The graph has a reduction semantics for a de Bruijn π-calculus and a late transition semantics with late bisimilarity, but no early semantics or early bisimilarity. A good expansion adds pages for the early transition semantics and strong early bisimilarity of the π-calculus and lists them as statement prerequisites here.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", *Logical Methods in Computer Science* 7(1:11) (2011), 1–44, doi:[10.2168/LMCS-7(1:11)2011](https://doi.org/10.2168/LMCS-7(1:11)2011), §2.4 (the instance Pi; representation of choice and match; polyadic π-calculus; polyadic synchronization eπ; lambda-calculus terms), §3.1, p. 15: the π-calculus considered (replication, no mismatch, no structural congruence), and the encodings of agents and actions; §2.5: Table 1 (Out, Case and Scope); §5.1, p. 33: Theorem 5.4 (π-calculus strong early bisimilarity and Pi bisimilarity coincide); §5.2, p. 34: Theorem 5.8 (structural laws of bisimilarity); §2.3 (first-order logic instance with encryption).
