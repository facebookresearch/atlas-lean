# Graduate disease taxonomy: what survives a change of classification?

A release can preserve an overall count while erasing the answer to an old subtype question. This course separates three tests: whether inheritance is logically warranted, whether a query can be recovered from a coarser histogram, and whether a descriptive subtype reproduces outside its discovery cohort.

## Entry and outcomes

Bring the [undergraduate exit skills](undergraduate.md): distinguish labels from concepts, orient the diamond and count distinct episodes. Also bring partial orders, matrix–vector multiplication and validation concepts (training versus held-out data and sampling variability). Work through units 1–4, then use the capstone to sign off on one query and reject another. You will prove a closure law, characterize recoverable queries, construct two indistinguishable inputs and interpret a held-out comparison. Pittsburgh’s [graduate BIOINF 2123 outline](https://catalog.upp.pitt.edu/preview_course.php?catoid=6&coid=8911) supplies the terminology/interoperability scope; [Buffalo BMI 508, October 17 and 24](https://ncorwiki.buffalo.edu/index.php?title=Biomedical_Ontology_2016&oldid=68292) supplies logical representation and types versus instances. Neither course outline is a proof source.

## 1. Which relation is transitive?

**Prerequisite: directed graphs and [partial orders](../../../../../Order/ordered-sets/partial-order.md).** Write $c\preceq d$ for semantic subsumption: in every admissible interpretation the extension of $c$ is contained in the extension of $d$. Inclusion composes and is reflexive; names with identical extensions in every interpretation need not coincide. This is a preorder on names and becomes a partial order after identifying mutually subsuming names. [OWL 2 Direct Semantics, second edition, §2.3.1, Table 5](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Class_Expression_Axioms) gives the subclass condition in an interpretation. [SKOS §8.3 (the subproperty and transitivity conditions), §8.6.6 and §10.6.8](https://www.w3.org/TR/2009/REC-skos-reference-20090818/#semantic-relations) instead distinguishes a direct `broader` assertion from `broaderTransitive` and a mapping from identity. None of these predicates by itself establishes biological causation.

For any preorder define $U(S)=\{d:\exists c\in S,\ c\preceq d\}$. Inclusion of seeds gives monotonicity; reflexivity gives $S\subseteq U(S)$; composing two witnesses gives $U(U(S))\subseteq U(S)$ and extensivity gives the reverse inclusion. Thus $U$ is an idempotent closure operator, and its fixed points are precisely upward-closed sets. With parent-to-child arrows a graph ancestor is **upward in the subsumption order but backward along the arrows**. Use reflexive transitive reachability through sound inclusion edges; it yields justified ancestors, not necessarily every semantic subsumption. Compare [Peng, Jiang and Radivojac §§3.1–3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC6022688/).

**Remove transitivity.** In the chain child, parent, grandparent, take only the identity and immediate-parent pairs. One pass from the child misses the grandparent; two passes include it. The one-step update remains monotone and extensive but is not idempotent. A DAG constraint alone did not repair it.

## 2. Audit the release map, not the clinical labels

**Prerequisite: unit 1 and disjoint atomic counts.** A fine partition refines a coarse partition of the same population if each fine block lies inside one coarse block. For nonempty fine blocks, that gives exactly one target per block. The overlapping concepts $A$ and $B$ are **not** such a partition. First work on their disjoint atoms, then validate the [versioned crosswalk relation](atomic-crosswalk.md): named source and target releases, valid endpoints, complete domain and one distinct target per source. Multiple old atoms sharing one target are permitted. An empty row and a row with two different targets are different audit failures. Structural validity does not certify the medical interpretation.

Write $T_{ki}=1$ if old atom $i$ maps to new bin $k$, and zero otherwise. Each column sums to one, so total mass is conserved. If two columns coincide, their unit histograms have identical images. This is where a valid classification change can lose information. [SKOS §10](https://www.w3.org/TR/2009/REC-skos-reference-20090818/#mapping) provides mapping vocabulary, not a guarantee that a mapping has this matrix form.

## 3. Which queries descend?

**Prerequisite: unit 2, functions and linear algebra.** Let $T:D\to Y$ map admissible fine data to coarse data and let $q:D\to Z$ be any query. There is a unique $h:T(D)\to Z$ such that $q(d)=h(T(d))$ for all $d$ **if and only if** for every $d,e\in D$, $T(d)=T(e)$ implies $q(d)=q(e)$. If $h$ exists, equal images give equal answers. Conversely define $h(y)$ by the answer of any preimage of $y$; existence of a preimage follows from using the image, independence from the fiber condition. Every image value is hit, so this factor is unique there, not necessarily on all of $Y$. This is [Tanaka, Reading 18, Proposition 18.1.1](https://www.hiroleetanaka.com/pdfs/2025-01-spring-3330-reading-18.pdf) applied to equality of images.

For an additive query on *all* atom histograms, the [unit-vector test](additive-query.md) is both necessary and sufficient: equal columns must have equal query weights. This is stronger than checking mass conservation or checking the answer on one sample. Two reporting systems support the same **specified comparisons** on a common population when each comparison can be evaluated from either representation with the same value on every admissible input. Apply the fiber test separately to each representation; for equal information about *all* queries their fiber partitions must coincide.

## 4. Validate a subtype, then identify what the test cannot say

**Prerequisite: pair counting, unit 2 and held-out sampling.** Freeze the discovery protocol: input features and their scale, missing-data policy, number of groups, distance, centers and a tie rule. In a distinct cohort, assign episodes using the frozen discovery rule and also cluster the held-out features independently with the prespecified method. Do not refit discovery centers or select the best number of clusters on this cohort. Compare *pairs*, not cluster names: names can be permuted without changing a partition. This is an external-cohort application of [Tibshirani and Walther (2005), §2, Eq. (2.1)](https://stat.uw.edu/wxs/Stat592-w2011/Literature/tibshirani-walther-prediction-strength-2005.pdf), not that paper’s cross-validation design verbatim.

For each held-out cluster of size at least two, divide the number of its unordered pairs put together by the frozen rule by the number of its unordered pairs. Take the minimum across held-out clusters (require all to have at least two members; otherwise report the score undefined). In an invented contingency table, the two held-out rows split across frozen labels as $(2,1)$ and $(0,3)$. Each row has three pairs; one pair agrees in the first row and all three in the second. The score is $\min(1/3,3/3)=1/3$. Swapping the two frozen label names changes nothing. Report group sizes, site and annotation coverage, and uncertainty from independent sampling units; the six invented episodes do not support a generalization claim.

**Frontier (empirical).** If a split reproduces in an independent cohort, does it modify a treatment effect rather than just baseline risk? [Sinha et al., *Thorax* (2022), Abstract, Methods and Results](https://pubmed.ncbi.nlm.nih.gov/34253679/) illustrate external checks of subphenotypes in two observational cohorts. Such agreement alone answers neither mechanism nor response. The latter needs a prespecified, adequately powered treatment-by-subtype contrast, for example in independent randomized data; a proposed mechanism needs separate biological and causal evidence. No treatment choice follows from this exercise.

## Capstone: sign off on one query, reject another

Use the same artificial episodes as the [undergraduate capstone](undergraduate.md). Old disjoint atoms $(a,b,x)$ mean $A$-only, $B$-only and $X$. The new release assigns the first and third to $u$, the second to $v$. No code is a real clinical code. Apply $T(a,b,x)=(a+x,b)$:

| Fine data | Coarse data $(u,v)$ | Old $A=a+x$ | Old $B=b+x$ | Old $B\ge6$? |
|---|---|---:|---:|---|
| $(3,2,4)$ | $(7,2)$ | 7 | 6 | yes |
| $(4,2,3)$ | $(7,2)$ | 7 | 5 | no |

The coarse data retain $A=u$ and the total $u+v=9$. The old $B$ count and even its threshold comparison fail the fiber test. More precisely, for fixed $(u,v)$, $x$ can be any integer from zero through $u$ and $a=u-x$. Thus old $B$ ranges over every integer in $[v,v+u]$, here $[2,9]$. No decoder can tell which member occurred without additional information. In matrix terms a shift from $x$ to $a$ preserves both coarse coordinates but changes the old $B$ weight.

**Missing annotations are a second information loss.** Suppose exactly one of the four $X$ episodes loses its only positive annotation; keep it eligible and all other assignments fixed. The nine-episode denominator remains nine; positive $A,B$ supports fall to six and five, and eight episodes now reach the root by an annotation path. If the one unknown may be any old atom, complete-data $B$ can be five or six. This is a bound, not an imputation. Without the “omissions only” hypothesis, a spurious $X$ annotation can increase the count, so monotonicity relative to the true annotations no longer follows.

**Deliverable.** Give the two release names, relation audit, recoverable-query formula, two fine vectors witnessing a lost comparison, and the missing-data bound. Say separately what the held-out experiment measures. These are mathematical decision models for reports, not personal medical recommendations.
