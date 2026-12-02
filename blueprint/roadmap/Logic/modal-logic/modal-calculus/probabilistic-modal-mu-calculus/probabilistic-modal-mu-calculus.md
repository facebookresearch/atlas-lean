# The probabilistic (quantitative) modal μ-calculus pLμ

The probabilistic modal μ-calculus, originally called the quantitative μ-calculus, keeps the syntax of Kozen's modal μ-calculus but changes what formulas mean.

On a system whose transitions lead to probability distributions, a formula denotes a function from states to $[0,1]$, a degree of truth, and the modalities take expectations over the distribution reached by a transition. This page fixes that semantics and contrasts it with the ordinary μ-calculus and with threshold-style probabilistic μ-calculi.

**Systems.** A probability distribution on a set $X$ is a map $d:X\to[0,1]$ with $\sum_{x}d(x)=1$; $\mathrm{supp}(d)=\{x : d(x)>0\}$ and $\delta_x$ is the point distribution at $x$. A *probabilistic labelled transition system* (PLTS) is $\mathcal{L}=\langle P,\{\xrightarrow{a}\}_{a\in L}\rangle$ with countable sets $P$ of states and $L$ of labels and relations $\xrightarrow{a}\subseteq P\times\mathcal{D}(P)$ such that each set $\{d : p\xrightarrow{a}d\}$ is countable. It is *non-probabilistic* (an ordinary LTS) if every distribution it uses is a point distribution.

**Syntax.** Formulas, in positive form, are
$F,G ::= X \mid F\wedge G \mid F\vee G \mid [a]F \mid \langle a\rangle F \mid \nu X.F \mid \mu X.F$,
with $X$ ranging over variables and $\nu X$, $\mu X$ binding $X$.

**Semantics.** $[0,1]^P$, ordered pointwise, is a complete lattice. An interpretation $\rho$ maps variables into $[0,1]^P$, and $\rho[f/X]$ updates it at $X$. The denotation $[\![F]\!]_\rho:P\to[0,1]$ is defined by

- $[\![X]\!]_\rho(p)=\rho(X)(p)$;
- $[\![G\vee H]\!]_\rho(p)=\max([\![G]\!]_\rho(p),[\![H]\!]_\rho(p))$ and $[\![G\wedge H]\!]_\rho(p)=\min([\![G]\!]_\rho(p),[\![H]\!]_\rho(p))$;
- $[\![\langle a\rangle G]\!]_\rho(p)=\bigsqcup_{p\xrightarrow{a}d}\sum_{q\in\mathrm{supp}(d)}d(q)\,[\![G]\!]_\rho(q)$ and $[\![[a]G]\!]_\rho(p)=\bigsqcap_{p\xrightarrow{a}d}\sum_{q\in\mathrm{supp}(d)}d(q)\,[\![G]\!]_\rho(q)$, suprema and infima taken in $[0,1]$ (so an empty supremum is $0$ and an empty infimum is $1$);
- $[\![\mu X.G]\!]_\rho=\mathrm{lfp}\,(f\mapsto[\![G]\!]_{\rho[f/X]})$ and $[\![\nu X.G]\!]_\rho=\mathrm{gfp}\,(f\mapsto[\![G]\!]_{\rho[f/X]})$.

Every clause is monotone, so the fixed points exist by the Knaster–Tarski theorem. A negation on closed formulas is definable by dualizing connectives, with $[\![\neg F]\!](p)=1-[\![F]\!](p)$.

**Three μ-calculi that should not be confused.**

- *Ordinary (Boolean) μ-calculus* $L\mu$: formulas over Kripke models or LTSs denote *sets* of states; $\wedge,\vee$ are intersection and union, $\Diamond,\Box$ quantify existentially and universally over successors, and $\mu,\nu$ are least and greatest fixed points on the powerset lattice.
- *Quantitative/probabilistic μ-calculus* pLμ (this page, "Qμ"): the same syntax, real-valued denotations, modalities as suprema or infima of expectations. Its operators cannot express qualitative thresholds such as "$F$ holds with probability $1$": the macros $\mathbb{P}_{>0}F:=\mu X.(F\odot X)$ and $\mathbb{P}_{=1}F:=\nu X.(F\cdot X)$ need the extra operators product, $[\![F\cdot G]\!]=[\![F]\!]\cdot[\![G]\!]$, and coproduct, $[\![F\odot G]\!]=1-(1-[\![F]\!])(1-[\![G]\!])$, of the extension pLμ⊙, whose denotations, unlike those of pLμ on finite systems, are not continuous in the free variables. The name "quantitative μ-calculus" is also used for unrelated non-probabilistic logics.
- *Threshold probabilistic μ-calculi* ("Pμ"): two-sorted logics over Markov chains in which a probabilistic quantifier $[\Phi]_{\bowtie p}$ turns a $[0,1]$-valued formula into a $\{0,1\}$-valued one, as in PCTL; see the page on the μp-calculus.

**Example.** On the PLTS with states $p,q$ where $p\xrightarrow{a}d_1$, $d_1(p)=\tfrac13$, $d_1(q)=\tfrac23$, and $p\xrightarrow{a}\delta_q$, while $q$ has no transitions, the value of $\langle a\rangle G$ at $p$ is the larger of $\tfrac13[\![G]\!](p)+\tfrac23[\![G]\!](q)$ and $[\![G]\!](q)$, and at $q$ it is $0$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattice.md)

## Proof depends on

None.

## Expansion

The existence of the fixed points uses the Knaster-Tarski theorem for monotone maps on the complete lattice [0,1]^P, which has no page in the graph; a good expansion adds it (Mio states it as Theorem 2.3, with the ordinal-iteration characterization). The comparison with the ordinary μ-calculus refers to the existing pages on μ-calculus formulas and satisfaction in Logic/modal-logic/modal-calculus, which are related reading, not prerequisites of this definition.

## Sources

- M. Mio, "On the equivalence of game and denotational semantics for the probabilistic μ-calculus", *Logical Methods in Computer Science* 8(2:07) (2012), 1–21, doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), §2, Definitions 2.1–2.2 (distributions, PLTS) and Theorem 2.3 (Knaster–Tarski); §3, Definition 3.4 (denotational semantics of pLμ) and Remark 3.5 (negation with $1-[\![F]\!]$); §1 (pLμ is the quantitative μ-calculus of Huth–Kwiatkowska and McIver–Morgan).
- M. Mio, "Probabilistic modal μ-calculus with independent product", *Logical Methods in Computer Science* 8(4:18) (2012), 1–36, doi:[10.2168/LMCS-8(4:18)2012](https://doi.org/10.2168/LMCS-8(4:18)2012), §1 (the name 'quantitative μ-calculus' and its reuse for non-probabilistic logics; the example PLTS of Figure 1; product and coproduct), §2 Definition 2.2 (non-probabilistic PLTS), §3 Definition 3.3, Lemma 3.4 and Proposition 3.5 (threshold macros, their semantics, non-continuity of pLμ⊙ and the resulting inexpressibility of the thresholds in pLμ).
- P. Castro, C. Kilmurray and N. Piterman, "Tractable probabilistic μ-calculus that expresses probabilistic temporal logics", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, Schloss Dagstuhl, 2015, 211–223, doi:[10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2 (Boolean μ-calculus over Kripke structures) and §3 (two-sorted μp-calculus with probabilistic quantification).
