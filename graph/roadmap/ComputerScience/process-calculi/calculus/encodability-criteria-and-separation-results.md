# Gorla: a uniform framework for encodability and separation

Five criteria pin down what a good encoding between process calculi is; their semantic criteria survive composition when the second translation respects the first target's behavioural equivalence.

**Theorem (Gorla, 2010).** A *process calculus* $\mathcal{L}$ here consists of a set of processes over a countably infinite set $\mathcal{N}$ of names, with free names $\mathrm{fn}(P)$, name substitutions, a set of operators building processes, a reduction relation $\to$ with reflexive-transitive closure $\Rightarrow$, a success predicate ($P \Downarrow$ means $P \Rightarrow P'$ for some $P'$ exhibiting the success process $\surd$ at top level), and a behavioural equivalence $\asymp$ that is *reduction-closed* ($P \asymp Q$ and $P \to P'$ imply $Q \Rightarrow Q'$ with $P' \asymp Q'$) and *success-respecting* ($P \asymp Q$ and $P \Downarrow$ imply $Q \Downarrow$). A process *diverges* if it has an infinite reduction sequence. A translation $[\![\cdot]\!] : \mathcal{L}_1 \to \mathcal{L}_2$ with a *renaming policy* $\varphi$, mapping each source name to a tuple of target names (with disjoint tuples for distinct names), is a *good encoding* if:

1. *Compositionality*: for every $k$-ary operator $\mathrm{op}$ of $\mathcal{L}_1$ and every finite $N \subseteq \mathcal{N}$ there is a $k$-hole context $C^N_{\mathrm{op}}$ of $\mathcal{L}_2$ with $[\![\mathrm{op}(S_1, \dots, S_k)]\!] = C^N_{\mathrm{op}}[[\![S_1]\!], \dots, [\![S_k]\!]]$ whenever $\mathrm{fn}(S_1, \dots, S_k) = N$.
2. *Name invariance*: for every substitution $\sigma$ and every $\sigma'$ with $\varphi(\sigma(a)) = \sigma'(\varphi(a))$ for all $a$, $[\![\sigma S]\!] = \sigma' [\![S]\!]$ if $\sigma$ is injective, and $[\![\sigma S]\!] \asymp_2 \sigma' [\![S]\!]$ otherwise.
3. *Operational correspondence*: completeness, $S \Rightarrow_1 S'$ implies $[\![S]\!] \Rightarrow_2 T \asymp_2 [\![S']\!]$ for some $T$; and soundness, $[\![S]\!] \Rightarrow_2 T$ implies $S \Rightarrow_1 S'$ and $T \Rightarrow_2 T' \asymp_2 [\![S']\!]$ for some $S'$ and $T'$, both for reduction sequences of any length.
4. *Divergence reflection*: if $[\![S]\!]$ diverges then $S$ diverges.
5. *Success sensitiveness*: $S \Downarrow_1$ if and only if $[\![S]\!] \Downarrow_2$.

Let $[\![\cdot]\!]_1 : \mathcal{L}_1 \to \mathcal{L}_2$ and $[\![\cdot]\!]_2 : \mathcal{L}_2 \to \mathcal{L}_3$ be good encodings, and assume that $\asymp_3$ is an equivalence relation and that $[\![\cdot]\!]_2$ preserves the intermediate equivalence: $T \asymp_2 T'$ implies $[\![T]\!]_2 \asymp_3 [\![T']\!]_2$. Then the composite $S \mapsto [\![[\![S]\!]_1]\!]_2$ satisfies operational correspondence (criterion 3, with respect to $\asymp_3$), divergence reflection and success sensitiveness. Compositionality and name invariance of the composite are not claimed: they require, in addition, compatibility of the second encoding's contexts and renaming policy with those of the first, and must be checked for the pair at hand.

## Expansion

Without the preservation hypothesis the first encoding's correspondence holds only up to $\asymp_2$, and the second translation need not map $\asymp_2$-equivalent targets to $\asymp_3$-equivalent ones, so nothing transports. With it, completeness composes as $[\![[\![S]\!]_1]\!]_2 \Rightarrow_3 U \asymp_3 [\![T]\!]_2 \asymp_3 [\![[\![S']\!]_1]\!]_2$. Soundness composes by applying soundness of the second encoding, then of the first, then completeness of the second, and using reduction-closure of $\asymp_3$ to let the residual follow the extra reductions. Divergence reflection and success sensitiveness compose directly. Name invariance does not compose automatically: the substitution induced at the intermediate level by an injective source substitution need not be injective on all intermediate names, so the exact-equality clause can degrade to $\asymp_3$ unless the renaming policies are chosen compatibly.

Separation results in the framework take the form of a contradiction derived from the criteria: one exhibits source behaviour, such as symmetric leader election, which the target cannot reproduce without violating name invariance or operational correspondence. The separation of the synchronous π-calculus with mixed choice from its asynchronous fragment is Palamidessi's theorem and is deliberately not restated here; this page covers only the criteria and their composition.

Key unstated prerequisites needed before this node is ready for formalization:

- The abstract notion of process calculus: names, substitution, multi-hole contexts, reduction, success and behavioural equivalence.
- Renaming policies, their composition, and the substitutions $\sigma'$ induced from $\sigma$.
- The composition argument for operational correspondence, using reduction-closure and transitivity of the target equivalence.
- At least one concrete good encoding instantiating the criteria, to validate the definitions.

## Depends on

- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)
- [One-hole lexical process contexts](structural-laws-under-calculus-observers/context.md)

## Proof depends on

- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)
- [One-hole lexical process contexts](structural-laws-under-calculus-observers/context.md)
- [Filling a composed context is iterated filling](structural-laws-under-calculus-observers/fill-comp.md)

## Sources

- D. Gorla, "Towards a unified approach to encodability and separation results for process calculi", Information and Computation 208(9) (2010), 1031–1053, [https://doi.org/10.1016/j.ic.2010.05.002](https://doi.org/10.1016/j.ic.2010.05.002) (the definition of a process calculus with success, the five criteria for a good encoding, and the role of the target equivalence in combining encodings).
