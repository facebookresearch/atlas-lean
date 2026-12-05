# The π-calculus is the psi-calculus Pi, and the bisimilarities agree

Psi-calculi generalize the π-calculus in three directions at once: channels and messages may be arbitrary terms, inputs may match patterns, and agents may carry assertions that decide conditions.

Choosing names as the only terms, a single trivial assertion and equality tests as conditions collapses all three, and what remains is the π-calculus with its usual early semantics and strong bisimilarity.

**The instance Pi.** Take $\mathbf{T}=\mathcal{N}$; $\mathbf{C}=\{a=b : a,b\in\mathcal{N}\}$; $\mathbf{A}=\{\mathbf{1}\}$; $\dot\leftrightarrow$ is $=$; $\otimes$ always returns $\mathbf{1}$; and $\vdash=\{(\mathbf{1},a=a) : a\in\mathcal{N}\}$, with capture-avoiding substitution of names for names. A π-calculus input $a(x).P$ is represented as $a(\lambda x)x.P$, the match $[a=b]P$ as $\mathbf{if}\ a=b\ \mathbf{then}\ P$, and choice $P+Q$ as $(\nu a)(\mathbf{case}\ a=a:P\ [\!]\ a=a:Q)$ with $a\#P,Q$. Write $[\![P]\!]_{\mathrm{Pi}}$ for the resulting translation of a π-calculus agent.

**Theorem.**

1. Transitions correspond: if $P\xrightarrow{\alpha}_\pi P'$ then $[\![P]\!]_{\mathrm{Pi}}\xrightarrow{[\![\alpha]\!]_{\mathrm{Pi}}}[\![P']\!]_{\mathrm{Pi}}$; and if $[\![P]\!]_{\mathrm{Pi}}\xrightarrow{\alpha'}P''$ then $P\xrightarrow{\alpha}_\pi P'$ for some $\alpha,P'$ with $[\![\alpha]\!]_{\mathrm{Pi}}=\alpha'$ and $[\![P']\!]_{\mathrm{Pi}}=P''$.
2. For π-calculus agents $P,Q$: $P\ \dot\sim_\pi\ Q$ (strong early bisimilarity) if and only if $[\![P]\!]_{\mathrm{Pi}}\ \dot\sim\ [\![Q]\!]_{\mathrm{Pi}}$.

In part 2, static equivalence and extension of arbitrary assertion hold trivially because $\mathbf{1}$ is the only assertion, and simulation follows from part 1.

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

The statement uses the π-calculus of Milner, Parrow and Walker with early transition semantics and strong early bisimilarity. The graph has a reduction semantics for a de Bruijn π-calculus and a late transition semantics with late bisimilarity, but no early semantics or early bisimilarity. A good expansion adds pages for the early transition semantics and strong early bisimilarity of the π-calculus and lists them as statement prerequisites here.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", *Logical Methods in Computer Science* 7(1:11) (2011), 1–44, doi:[10.2168/LMCS-7(1:11)2011](https://doi.org/10.2168/LMCS-7(1:11)2011), §2.4 (the instance Pi; representation of choice and match; polyadic π-calculus; polyadic synchronization eπ; lambda-calculus terms), §3.1: Lemmas 3.1–3.3 (substitution, names and transition correspondence for Pi), §5.1: Theorem 5.4 (π-calculus strong early bisimilarity and Pi bisimilarity coincide) with its proof, §2.3 (first-order logic instance with encryption).
