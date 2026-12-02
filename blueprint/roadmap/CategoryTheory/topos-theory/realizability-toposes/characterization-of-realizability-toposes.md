# Frey's characterization of realizability toposes

Combining the characterization of partitioned assemblies with the description of realizability toposes as exact completions, Frey characterized the categories equivalent to a realizability topos.

**Terminology.** An *exact category* is a finite-limit category with pullback-stable regular-epi/mono factorizations in which every equivalence relation is a kernel pair. An object $P$ is *projective* if for every regular epimorphism $e : Y \to X$ and every $f : P \to X$ there is $g : P \to Y$ with $e g = f$. A category *has enough projectives* if every object is the codomain of a regular epimorphism from a projective. $\Gamma = \mathcal X(1, -)$ is the global-sections functor. When $\Gamma$ has a right adjoint, closed arrows and discrete or separated objects are understood as in [the characterization of partitioned assemblies](characterization-of-partitioned-assemblies.md).

**Theorem (Frey).** A locally small category $\mathcal X$ is equivalent to a realizability topos $\mathbf{RT}(A)$ over a PCA $A$ (in Frey's sense) if and only if

1. $\mathcal X$ is exact and locally cartesian closed;
2. $\mathcal X$ has enough projectives, and the projective objects are closed under finite limits in $\mathcal X$;
3. $\Gamma : \mathcal X \to \mathbf{Set}$ has a right adjoint that factors through the full subcategory of projectives;
4. there is a discrete and separated projective object $G$ admitting a closed map from every other projective object.

**About the proof.** By a result of Robinson and Rosolini, generalized to all PCAs, $\mathbf{RT}(A)$ is the exact completion of $\mathbf{PAsm}(A)$. Exact completions are the exact categories with enough projectives closed under finite limits, and their projectives recover the original category. Frey's characterization of $\mathbf{PAsm}(A)$ then gives a version of the theorem phrased through the full subcategory of projectives. Lemmas on exact completions of local categories, together with a theorem of Carboni and Rosolini (an exact completion is locally cartesian closed exactly when its projectives form a w.l.c.c. category), turn those conditions into conditions 1–4 on $\mathcal X$ itself.

## Depends on

- [Categories of partitioned assemblies are the w.l.c.c. local categories with a discrete generic object](characterization-of-partitioned-assemblies.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)

## Proof depends on

- [Categories of partitioned assemblies are the w.l.c.c. local categories with a discrete generic object](characterization-of-partitioned-assemblies.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)

## Expansion

- Missing subresult: RT(A) ≃ PAsm(A)_ex, the exact completion of partitioned assemblies (Frey Theorem 4.2, stated without proof; Robinson–Rosolini 1990, 2.2 and 4.2, for K1; Hofstra–van Oosten 2003, §2.3, in general). The source notes that this uses the axiom of choice.
- Missing subresult: characterization of exact completions (Frey Theorem 4.1, attributed to Robinson–Rosolini 1990, Proposition 4.1).
- Missing subresult: Carboni–Rosolini 2000, an exact completion is locally cartesian closed iff its category of projectives is w.l.c.c.
- Missing link: the RT(A) of this theorem is the tripos-theoretic topos for PCAs in Frey's generalized sense; its identification with this batch's standard-realizability-topos page (Longley's EC(Ass(A)), classical PCAs) is not established by the sources read.

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Section 4, the definition of exact categories and projectives, Theorems 4.1 and 4.2 with the remarks after them (pp. 12–13), Proposition 4.3, Lemmas 4.4–4.5 and Theorem 4.6 (pp. 13–14). Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
