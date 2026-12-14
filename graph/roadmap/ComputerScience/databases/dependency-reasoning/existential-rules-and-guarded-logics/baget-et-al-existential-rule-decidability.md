# Baget-Leclere-Mugnier-Salvat: decidability paradigms for existential rules

Existential rules have decidable fact entailment when breadth-first saturation becomes stationary up to equivalence (fes), when the cores of its stages have bounded treewidth (bts), or when backward rewriting is finite up to generality (fus). Every fes is a bts, and recognizing each class is undecidable.

**Theorem (Baget, Leclère, Mugnier and Salvat, 2011).** A *∀∃-rule* is $R = (H, C)$, read as $\forall \bar x\, (H \to \exists \bar z\, C)$, where $H$ and $C$ are finite conjunctions of atoms, $\bar x = \mathrm{var}(H)$ and $\bar z = \mathrm{var}(C) \setminus \mathrm{var}(H)$. A *fact* is a finite existentially closed conjunction of atoms. If $\pi$ is a homomorphism from $H$ to a fact $F$, the application of $R$ along $\pi$ is $\alpha(F, R, \pi) = F \cup \pi^{\mathrm{safe}}(C)$, which renames the variables of $\bar z$ to fresh variables. The direct saturation $\alpha(F, \mathcal{R})$ adds, at once, $\pi^{\mathrm{safe}}(C)$ for every rule $(H, C) \in \mathcal{R}$ and every homomorphism $\pi : H \to F$, including homomorphisms already used at earlier steps. The breadth-first saturation is $\alpha_0(F, \mathcal{R}) = F$ and $\alpha_{k+1} = \alpha(\alpha_k, \mathcal{R})$, with $\alpha_\infty = \bigcup_k \alpha_k$. Write $\equiv$ for homomorphic equivalence. Then $F, \mathcal{R} \models Q$ for a fact $Q$ if and only if $Q$ maps homomorphically into $\alpha_\infty(F, \mathcal{R})$. Call a finite rule set $\mathcal{R}$:

- a *finite expansion set* (fes) if for every fact $F$ there is $k$ with $\alpha_k(F, \mathcal{R}) \equiv \alpha_{k+1}(F, \mathcal{R})$;
- a *bounded-treewidth set* (bts), in the saturation form used here, if for every fact $F$ there is $b$ such that $\mathrm{tw}(\mathrm{core}(\alpha_k(F, \mathcal{R}))) \le b$ for every $k$, where treewidth is that of the Gaifman graph of terms;
- a *finite unification set* (fus) if for every fact $Q$ there is a finite set $\mathcal{Q}$ of $\mathcal{R}$-rewritings of $Q$ (by piece-unifiers) such that every $\mathcal{R}$-rewriting of $Q$ is mapped to by a member of $\mathcal{Q}$.

Then:

(i) entailment is decidable for every fixed fes, every fixed bts and every fixed fus;

(ii) every fes is a bts;

(iii) range-restricted rules, weakly acyclic rule sets, and rule sets with an acyclic graph of rule dependencies are fes. Frontier-guarded and weakly frontier-guarded rule sets are bts. Atomic-hypothesis rules and domain-restricted rules are fus;

(iv) deciding whether a given finite rule set is a fes, a bts, or a fus is undecidable.

The saturation form of bts matters for (ii). The source's Definition 17 bounds $\mathrm{tw}(\mathrm{core}(F'))$ over every $\mathcal{R}$-derivation $F'$, including derivations that skip applications. Take $A(x) \to E(x,x)$, $A(x) \to \exists y\, (A(y) \wedge E(x,y))$ and $E(x,y) \wedge E(y,z) \to E(x,z)$. From $F = A(a)$ we have $\alpha_2 \equiv \alpha_1 \equiv \{A(a), E(a,a)\}$, so the set is a fes. But a derivation that never applies the loop rule builds an $E$-transitive chain with no loops, whose core is the whole chain, and its treewidth is unbounded. The classes in (iii) that the source proves bts satisfy its Definition 17, hence also the saturation form.

## Expansion

Soundness and completeness of saturation is Theorem 2. For (i): for fes, compute $\alpha_k$ until $\alpha_k \equiv \alpha_{k+1}$; then every later stage is equivalent to $\alpha_k$, and $Q$ is tested against it (Property 5). For fus, breadth-first backward chaining keeps a set of most general rewritings, which stays finite, and tests them against $F$ (Property 6). For bts, the proof of Theorem 4 uses the bound only through $\alpha^c_k(F, \mathcal{R}) \cong \mathrm{core}(\alpha_k(F, \mathcal{R}))$. Treewidth compactness gives a model of $F \wedge \mathcal{R} \wedge \neg Q$ of bounded treewidth whenever that formula is satisfiable, and first-order classes with the bounded-treewidth model property are decidable.

For (ii), in this same model: if $\alpha_{k_0} \equiv \alpha_{k_0+1}$, then $\alpha(\cdot, \mathcal{R})$ preserves $\equiv$, so by induction $\alpha_k \equiv \alpha_{k_0}$ for all $k \ge k_0$. Equivalent facts have isomorphic cores, so $\mathrm{core}(\alpha_k) \cong \mathrm{core}(\alpha_{k_0})$ for $k \ge k_0$. Every core therefore has treewidth at most $\max_{k \le k_0} |\mathrm{term}(\alpha_k)|$. For (iii), see §5 of the source: range-restricted and disconnected rules, weakly acyclic and acyclic-GRD rule sets (§5.1), Property 11 and Theorem 7 for (weakly) frontier-guarded rules, and Properties 15 and 16 for fus. For (iv), Theorem 5 adds the rules $(\emptyset, F)$ and $(Q, U)$ with $U$ the all-true fact. If $F, \mathcal{R} \models Q$, the extended set saturates to $U$ and lies in all three classes (Lemma 2, using (ii) for bts). A decider for any of the classes would then decide entailment, which is undecidable.

Key unstated prerequisites needed before this node is ready for formalization:

- Facts, homomorphisms, cores and the safe substitution, together with breadth-first saturation and Theorem 2.
- The lemma that $\alpha(\cdot, \mathcal{R})$ preserves homomorphic equivalence, and that equivalent facts have isomorphic cores.
- Missing lemma: treewidth compactness, and decidability of first-order classes with the bounded-treewidth model property, both cited by the source.
- Piece-unifiers and the rewriting operator, with soundness and completeness of backward chaining (Theorem 3).

## Depends on

- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Query answering under tuple-generating dependencies is undecidable with a single unguarded rule](../guarded-tgds/query-answering-under-tgds-is-undecidable-with-one-unguarded-rule.md)
- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)
- [Weakly acyclic dependencies have polynomially bounded chase](../../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)

## Sources

- J.-F. Baget, M. Leclère, M.-L. Mugnier and E. Salvat, "On rules with existential variables: walking the decidability line", *Artificial Intelligence* 175(9–10) (2011), 1620–1654, [doi:10.1016/j.artint.2011.03.002](https://doi.org/10.1016/j.artint.2011.03.002). Numbering follows the authors' pre-publication copy of the journal article: Definitions 6–9 (rules, application, derivation, $k$-saturation), Theorem 2, Definitions 15–18, Properties 5–6, Theorem 4 and its proof, Theorem 5 with Lemmas 1–2, §5 (Property 11, Theorem 7, Properties 15–16).
