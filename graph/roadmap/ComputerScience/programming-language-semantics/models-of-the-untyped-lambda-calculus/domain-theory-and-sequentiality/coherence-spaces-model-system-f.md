# Girard: coherence spaces and the qualitative model of System F

Interpreting System F types as stable functors on coherence spaces with embeddings, and universal types by the traces of such functors, gives a model in which every term denotes a uniform family of stable maps invariant under reduction.

**Theorem (Girard, 1986).** A coherence space $A$ is a set $|A|$ of tokens with a reflexive symmetric coherence relation; its points (cliques) are the sets of pairwise coherent tokens. Stable maps $A \to B$ are presented by their traces, and the stable function space $A \Rightarrow B$ has tokens $(x, \beta)$ with $x$ a finite clique of $A$ and $\beta \in |B|$, where $(x, \beta)$ and $(x', \beta')$ are coherent when $x \cup x'$ being a clique implies that $\beta$ and $\beta'$ are coherent and that $\beta = \beta'$ forces $x = x'$. Let $\mathbf{Gem}$ be the category of coherence spaces with embeddings (injections on tokens that preserve and reflect coherence). A *variable coherence space* in $n$ arguments is a functor $\mathbf{Gem}^n \to \mathbf{Gem}$ preserving directed unions and pullbacks. Every such functor $F$ is determined by its trace: the set of pairs $(\vec{A}, \alpha)$ with each $A_i$ finite and $\alpha \in |F(\vec{A})|$ not in the image of $F(\vec{e})$ for any tuple $\vec{e}$ of non-surjective embeddings into $\vec{A}$, taken up to isomorphism. Interpret each System F type $\sigma$ with free type variables among $\alpha_1, \dots, \alpha_n$ as a variable coherence space $[\![\sigma]\!]$ in $n$ arguments, with type variables as projections, $\sigma \to \tau$ by the stable function space and $\forall \alpha. \sigma$ as the coherence space whose tokens are the trace elements $(A, \beta)$ of $A \mapsto [\![\sigma]\!](\vec{B}, A)$ at the given $\vec{B}$, two such tokens $(A, \beta)$ and $(A', \beta')$ being coherent when for every coherence space $C$ and embeddings $e : A \to C$, $e' : A' \to C$ the images of $\beta$ and $\beta'$ in $[\![\sigma]\!](\vec{B}, C)$ are coherent. Then:

1. Every typing judgement $\alpha_1, \dots, \alpha_n;\, x_1 : \sigma_1, \dots, x_m : \sigma_m \vdash t : \tau$ denotes a family of stable maps $[\![t]\!]_{\vec{B}} : [\![\sigma_1]\!](\vec{B}) \times \dots \times [\![\sigma_m]\!](\vec{B}) \to [\![\tau]\!](\vec{B})$, natural in $\vec{B}$ with respect to embeddings, defined by induction on the derivation, with type abstraction and type application interpreted through the trace.
2. The interpretation validates the substitution lemmas for terms and types and is invariant under $\beta$-reduction for term and type abstractions: if $t$ reduces to $t'$ then $[\![t]\!] = [\![t']\!]$.

## Expansion

The model is built in three steps. First, stable functors $\mathbf{Gem}^n \to \mathbf{Gem}$ are shown to be determined by their traces (Girard's normal form theorem for such functors), so that quantifying over all coherence spaces reduces to quantifying over finite ones up to isomorphism; this is the uniformity that replaces an intersection over instances, which is not available because different instances do not share a common token set. Second, the trace of $A \mapsto [\![\sigma]\!](\vec{B}, A)$ with the coherence above is shown to be a coherence space and to depend functorially and stably on $\vec{B}$, so that $\forall$ again produces a variable coherence space. Third, terms are interpreted by induction on typing, a type abstraction giving the uniform family of its instances and a type application selecting the instance, and the substitution lemmas give invariance under reduction.

This semantic soundness theorem is separate from strong normalization of System F, which Girard proves syntactically with reducibility candidates; the model does not by itself give normalization.

Key unstated prerequisites needed before this node is ready for formalization:

- Coherence spaces, cliques, stable maps with their traces, and the stable function space.
- The category of coherence spaces and embeddings, stable functors on it, and the normal form theorem identifying a stable functor with its trace.
- The construction of the quantified coherence space from a trace and its functoriality in the remaining arguments.
- The interpretation of typing derivations as natural families of stable maps and the substitution lemmas for term and type variables.

## Depends on

- [System F in Church style](../../../type-systems-and-lambda-calculi/normalization-and-logical-relations/system-f-in-church-style.md)

## Proof depends on

- [System F in Church style](../../../type-systems-and-lambda-calculi/normalization-and-logical-relations/system-f-in-church-style.md)

## Sources

- J.-Y. Girard, "The system F of variable types, fifteen years later", *Theoretical Computer Science* 45(2) (1986), 159–192, [https://doi.org/10.1016/0304-3975(86)90044-7](https://doi.org/10.1016/0304-3975(86)90044-7) (coherence spaces, stable functors on embeddings and their normal form theorem, and the interpretation of System F with universal types given by traces).
