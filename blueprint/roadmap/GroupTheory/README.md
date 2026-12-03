# Group Theory

Group theory studies symmetry through groups, actions, subgroups, quotients, and structural decompositions.

## Curriculum and reading order

This sequence starts with an undergraduate algebra course, continues through a first graduate course in group theory, and branches into graduate specializations. It is a course map, not a universal syllabus or a claim of completed formal proofs. The undergraduate route follows MIT 18.703, lectures 1–12, supplemented by Milne's treatment of alternating groups, prime-power groups and solvability. The graduate core uses Milne, Chapters 2–7, and Etingof et al. for induced representations and character-theoretic applications. Hall, Fitting and Carter theory extend that core using the sources on their individual pages. Löh's courses supply the geometric and cohomological branches; the profinite and Lie-group continuations are navigation to the existing catalogs. Level describes reading prerequisites, not formalization status.

### Undergraduate core

Prerequisites are proofs with sets, maps and equivalence relations, elementary divisibility and modular arithmetic. Linear algebra is needed only for the representation-theory extension.

1. **Groups and examples.** Start with [groups, subgroups and quotients](group-basics/README.md): group axioms, inverses, cancellation, homomorphisms and generated subgroups. Work concretely with cyclic, symmetric, dihedral, quaternion and matrix groups. Distinguish a group from a chosen presentation of it.
2. **Cyclic groups and element orders.** Relate generators, powers and subgroups of [cyclic groups](group-basics/cyclic-groups/README.md) to divisibility; use [element orders](orders-and-spectra/element-orders/README.md) and [Lagrange's theorem](group-basics/lagrange-theorem.md). Apply the [power-by-group-order identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1207 "pow_card_eq_one'") to Euler's and Fermat's congruences. Learn why the converse of Lagrange's theorem fails and why coprimality matters for the order of a product.
3. **Cosets and quotients.** Compute [indices and normality](group-basics/cosets-index-and-normality/README.md), construct quotient groups and kernels, and use the [first](group-basics/first-isomorphism-groups.md), [second](group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md) and [third](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Basic.lean#L345 "QuotientGroup.quotientQuotientEquivQuotient") isomorphism theorems and the [subgroup correspondence](group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md). Distinguish homomorphic images from arbitrary quotients.
4. **Permutations.** Compute [disjoint-cycle decompositions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Factors.lean#L509 "Equiv.Perm.cycleFactorsFinset_eq_finset"), orders and signs; study [generation by transpositions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L121 "Equiv.Perm.closure_isSwap") and [3-cycles](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L203 "Equiv.Perm.closure_three_cycles_eq_alternating") and the [simplicity of alternating groups](permutation-groups/symmetric-groups/alternating-group-simple.md) in the appropriate degrees. The [braid and Artin group](presentations-and-decision-problems/braid-and-artin/README.md) branch extends the braid-group examples in the MIT syllabus.
5. **Actions and counting.** Translate an action into a permutation representation and prove [Cayley's embedding theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Subgroup.lean#L72 "Equiv.Perm.subgroupOfMulAction"); compute [orbits and stabilizers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L184 "MulAction.card_orbit_mul_card_stabilizer_eq_card_group"), identify each orbit with a [coset space](permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md), and [count orbits by fixed points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267 "MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group"). Apply the [class equation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/ClassEquation.lean#L50 "Group.nat_card_center_add_sum_card_noncenter_eq_card") to centers and prime-power groups.
6. **Products and abelian structure.** Distinguish [external products](group-basics/products-and-standard-examples/direct-product-of-groups.md) and [internal direct products](group-basics/products-and-standard-examples/internal-direct-product-criterion.md), calculate orders in products, and classify finite and finitely generated abelian groups using the [invariant-factor and cyclic-summand decompositions](abelian-groups/structure-of-finitely-generated-abelian-groups/README.md). Learn both existence and uniqueness, rather than only writing down examples.
7. **Sylow theory and small groups.** Combine Cauchy's theorem with [Sylow theory](sylow-and-hall-subgroups/README.md): existence, containment, conjugacy, the divisibility and congruence restrictions on the number of Sylow subgroups, and normality tests. Use these tools to classify groups of selected small orders; do not infer a classification from the order alone.
8. **Solvability and applications.** Introduce the [commutator subgroup and abelianization](commutators-and-engel-conditions/README.md), derived series and [solvable groups](soluble-finite-groups/solvable-group.md). Continue, when the field-theory prerequisites are available, to the separate [Galois correspondence](../FieldTheory/galois-theory/galois-correspondence-and-fixed-fields/README.md) and [solvability by radicals](../FieldTheory/galois-theory/solvability-by-radicals/README.md).

### Graduate algebraic core

The undergraduate core is the prerequisite. Modules, tensor products and basic ring theory enter at the character-theory stage.

1. **Structure-preserving maps and permutation actions.** Study automorphism groups, inner and outer automorphisms and characteristic subgroups in [automorphisms](automorphisms/README.md). Distinguish characteristic, normal and subnormal subgroups. Return to [permutation groups](permutation-groups/README.md) for blocks, primitive and multiply transitive actions, and the relation between primitive actions and maximal point stabilizers.
2. **Constructing extensions.** Build semidirect products from homomorphisms into automorphism groups; recognize internal semidirect decompositions; compare split and nonsplit [group extensions](extensions-and-cohomology/README.md). Include equivalence of extensions and the existence and conjugacy assertions in Schur–Zassenhaus with their exact hypotheses.
3. **Series and composition factors.** Develop subnormal series, refinements, composition series and Jordan–Hölder uniqueness. Use [soluble finite groups](soluble-finite-groups/README.md) to compare composition, chief, derived and central series instead of treating them as interchangeable. Study groups with operators and Krull–Schmidt for finite direct decompositions; infinite versions require chain conditions.
4. **Nilpotent and finite p-groups.** Compare the upper and lower central series and the subgroup/quotient behavior of nilpotence. Follow [commutators and central series](commutators-and-engel-conditions/README.md) and [finite p-groups](finite-p-groups/README.md), including maximal subgroups, the normalizer condition, [Frattini quotients and Burnside's basis theorem](finite-p-groups/frattini-quotients-of-p-groups/README.md).
5. **Finite solvable structure and transfer.** Study [Hall subgroups](sylow-and-hall-subgroups/hall-subgroups/README.md), [Fitting and Frattini structure](soluble-finite-groups/fitting-and-frattini-subgroups/README.md) and [Carter subgroups](soluble-finite-groups/carter-subgroups/README.md). Extend Sylow theory with the transfer homomorphism and Burnside's normal p-complement theorem, using their pinned Mathlib statements. Keep finite solvability assumptions visible; properties of Sylow subgroups do not automatically extend to all Hall subgroups.
6. **Free constructions and presentations.** Use the universal property of a [free group](free-groups/free-group.md), reduced words, generators and relations, presentations and Coxeter groups. Continue to [free products and decomposition theorems](free-groups/free-products/README.md) and the [subgroup theory of free groups](free-groups/subgroups-of-free-groups/README.md), including Nielsen–Schreier and the Schreier index formula.
7. **Representations and characters.** Follow [finite-group representations](../RepresentationTheory/finite-group-representations/README.md): invariant subspaces, irreducibility, complete reducibility, Maschke's theorem, Schur's lemma, characters, orthogonality, the regular representation and the group algebra. Then use [characters of finite groups](characters-of-finite-groups/README.md) for character tables, induction and restriction, reciprocity and structural applications. Do not transfer characteristic-zero conclusions to modular representations without their hypotheses.
8. **From structure to classification.** Apply actions, Sylow theory, extensions, abelian decomposition and characters to explicit examples. Use alternating-group simplicity in the core; the [finite-simple-group catalog](finite-simple-groups/README.md) leads onward to classification-era structure theory. [Burnside's two-prime theorem](characters-of-finite-groups/burnside-s-p-a-q-b-theorem/burnside-paqb.md) is a major character-theoretic application, treated in Etingof et al., §4.5. A classification theorem and a complete proof of the classification are different course goals.

### Graduate specialization paths

These branches are not prerequisites for one another. They describe further graduate study, with canonical pages retained in their mathematical subjects rather than duplicated here.

- **Combinatorial and geometric groups.** Start with presentations, free and amalgamated products, HNN extensions, free actions on trees and the ping-pong lemma. Study the virtual freeness of $\mathrm{SL}_2(\mathbb Z)$ and the Tits alternative; full Bass–Serre theory is a later continuation. Relate [Cayley graphs](../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md) to [word metrics, quasi-isometries and the Švarc–Milnor lemma](geometric-group-theory/word-metrics-and-quasi-isometries/README.md), then to [growth](geometric-group-theory/growth-of-groups/README.md) and [hyperbolic groups](geometric-group-theory/hyperbolic-groups/README.md), following Löh 2022. For [amenability](geometric-group-theory/amenable-groups/README.md), use Löh 2019, §2.1.2. Distinguish invariants of a group from choices of finite generating sets; topology and metric geometry enter in this branch.
- **Algorithmic group theory.** Begin with [presentations and decision problems](presentations-and-decision-problems/README.md), normal forms, rewriting, coset enumeration and the word/conjugacy/membership problems. A successful procedure for free or hyperbolic groups is not an algorithm for arbitrary finite presentations. Existing undecidability pages form a separate boundary of the algorithmic curriculum.
- **Cohomology and extensions.** With modules and homological algebra, follow [group cohomology](../RepresentationTheory/group-cohomology/README.md). Löh's notes give four views: the basic view (group rings, bar resolutions, invariants and coinvariants, low-degree homology, Hopf's formula, extensions with abelian kernel, Shapiro and transfer); the geometric view ([bounded cohomology](extensions-and-cohomology/bounded-cohomology-of-groups/README.md), amenability, quasi-morphisms and stable commutator length); the derived view (Tor, Ext, the Hochschild–Serre spectral sequence, Künneth and universal coefficients); and the topological view (classifying spaces, cohomological dimension and free actions on spheres). [Tate cohomology and the Herbrand quotient](../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/README.md) and [inflation and restriction](../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md) form a further number-theoretic continuation, sourced on their own pages rather than attributed to Löh. Expansion nodes specify prerequisites still to separate.
- **Profinite and topological groups.** Study inverse limits of finite groups, residual finiteness, profinite completions, pro-p groups and continuous homomorphisms under [profinite and topological groups](profinite-and-topological-groups/README.md). Use [topological groups](../Topology/topological-groups/README.md) for the general topological foundations and [continuous cohomology](../RepresentationTheory/group-cohomology/README.md) when coefficients and continuity matter. Abstract and continuous cohomology are not interchangeable.
- **Linear, Lie and compact groups.** Continue from matrix examples to [linear groups](linear-groups/README.md), Lie groups and Lie algebras, exponential maps, closed subgroups, compact groups and their representations. The canonical continuation is [topological and Lie-group representations](../RepresentationTheory/lie-and-topological-representations/README.md), including Peter–Weyl and Schur–Weyl; local fields and algebraic groups lead onward to [reductive groups](../RepresentationTheory/reductive-groups-over-local-fields/README.md).
- **Further finite and infinite structure.** Branch into [group rings](group-rings/README.md), modular representation theory, [orderable groups](orderable-groups/README.md), [periodic and locally finite groups](periodic-and-locally-finite-groups/README.md), or varieties and equations. These catalogs contain both established results and research problems; an open problem is not a theorem in the core sequence.

### Exercise spine

A reading course should require calculations as well as statements and proofs:

- Compare cyclic groups, the Klein four group, dihedral groups and the quaternion group using orders, centers and subgroup lattices.
- Compute cycle type, sign, centralizer and conjugacy class in a small symmetric group; check orbit–stabilizer by both calculations.
- Count colorings under a specified finite symmetry group with Burnside's lemma, recording fixed colorings for each symmetry.
- List the abelian groups of order 72 in invariant-factor and elementary-divisor form, and explain why the two lists agree.
- Classify groups of orders 6, 8 and 15, distinguishing the existence of a semidirect product from uniqueness up to isomorphism.
- Compare a composition series, a derived series and a central series on concrete groups; use a nonsolvable example to test which arguments fail.
- Compute the character table of the symmetric group on three letters, decompose its permutation representation and check the dimension-squared identity.
- Reduce words in a free group, calculate a finite-index subgroup's rank and compare Cayley graphs under two generating sets.
- In a cohomology course, calculate low-degree cohomology for cyclic groups with an explicitly stated module action; in a profinite course, specify continuity and the coefficient topology.

### Curriculum sources

- MIT, **18.703 Modern Algebra**, Spring 2014, [syllabus](https://math.mit.edu/classes/18.703/2014sp/syllabus.pdf), lectures 1–12 for the undergraduate group-theory scope. The later ring and field lectures are adjacent courses, not additional group-theory prerequisites.
- J. S. Milne, **Group Theory**, version 4.01 (2025), [course notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapters 1–7 and the exercises. The notes describe their origin as a first-year graduate course, with undergraduate abstract algebra as prerequisite.
- Etingof et al., **Introduction to representation theory**, January 10, 2011, [lecture notes](https://math.mit.edu/~etingof/replect.pdf), §§3.1–3.8 for finite-group representations and characters, §4.1 for Frobenius–Schur, §4.5 for Burnside's theorem, and §§4.8–4.10 for induction, Mackey and Frobenius reciprocity.
- Clara Löh, **Geometric Group Theory**, lecture notes, July 29, 2022, [course text](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Chapters 1–6, and the [course outline](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/).
- Clara Löh, **Group Cohomology**, lecture notes, July 30, 2019, [course text](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Chapters 1–4. This specifies the cohomological specialization, not a prerequisite for the undergraduate path.

## Research overview

No single field dominates the subject; the largest,
[characters of finite groups](characters-of-finite-groups/README.md), has about an eighth of its articles. Its largest
topic leads up to [Burnside's $p^a q^b$ theorem](characters-of-finite-groups/burnside-s-p-a-q-b-theorem/README.md),
that a group of order $p^a q^b$ is solvable, and the field also has the
[Frobenius determinant theorem](characters-of-finite-groups/frobenius-group-determinant/README.md) on the
factorization of the group determinant and the
[McKay conjecture](characters-of-finite-groups/mckay-conjecture/README.md), the Cabanes–Späth theorem that a finite
group and the normalizer of a Sylow $p$-subgroup have equally many irreducible characters of degree prime to $p$. The
theory of [finite simple groups](finite-simple-groups/README.md) includes the Gorenstein–Walter theorem on simple
groups with dihedral Sylow $2$-subgroups, and [soluble finite groups](soluble-finite-groups/README.md), the second
largest field, are studied through [formations and Fitting classes](soluble-finite-groups/formations/README.md).

On the infinite side, [geometric group theory](geometric-group-theory/README.md) covers growth, amenability,
hyperbolicity, Thompson's group $F$ and
[property (T)](geometric-group-theory/property-t-for-automorphism-groups-of-free-group/README.md) for
$\operatorname{Aut}(F_n)$ with $n \ge 6$. [Free groups](free-groups/README.md) appear with their subgroups and
automorphisms, and [presentations and decision problems](presentations-and-decision-problems/README.md) include
[braid and Artin groups](presentations-and-decision-problems/braid-and-artin/README.md), a finitely presented group
with unsolvable [word problem](presentations-and-decision-problems/word-problem-for-groups/README.md) (Novikov and
Boone) and finitely presented infinite simple groups. [Permutation groups](permutation-groups/README.md) run from
Frobenius groups to highly homogeneous and cofinitary groups on infinite sets, and in
[group rings](group-rings/README.md) Gardam's unit in $\mathbb{F}_2[P]$, for a torsion-free group $P$, disproves
[Kaplansky's unit conjecture](group-rings/kaplansky-s-unit-conjecture/README.md).

- [Abelian groups](abelian-groups/README.md)
- [Group orders, element orders and spectra](orders-and-spectra/README.md)
- [Conjugacy classes](conjugacy-classes/README.md)
- [Finite simple groups and involutions](finite-simple-groups/README.md)
- [Generation of groups](generation/README.md)
- [Sylow and Hall subgroups](sylow-and-hall-subgroups/README.md)
- [Subgroup embedding and subgroup lattices](subgroup-embedding/README.md)
- [Soluble and supersoluble finite groups](soluble-finite-groups/README.md)
- [Factorized groups](factorized-groups/README.md)
- [Finite p-groups](finite-p-groups/README.md)
- [Characters of finite groups](characters-of-finite-groups/README.md)
- [Permutation groups and group actions](permutation-groups/README.md)
- [Free groups and their automorphisms](free-groups/README.md)
- [Presentations and decision problems](presentations-and-decision-problems/README.md)
- [Geometric group theory](geometric-group-theory/README.md)
- [Orderable groups](orderable-groups/README.md)
- [Varieties, quasivarieties and equations](varieties-and-equations/README.md)
- [Commutators, word maps and Engel conditions](commutators-and-engel-conditions/README.md)
- [Automorphisms of groups](automorphisms/README.md)
- [Periodic and locally finite groups](periodic-and-locally-finite-groups/README.md)
- [Profinite and topological groups](profinite-and-topological-groups/README.md)
- [Linear groups](linear-groups/README.md)
- [Group rings](group-rings/README.md)
- [Combinatorics in groups](combinatorics-in-groups/README.md)
- [Group extensions and cohomology](extensions-and-cohomology/README.md)
- [Not yet classified](not-yet-classified/README.md)
- [Groups, subgroups and quotients](group-basics/README.md)
- [Semigroups and monoids](semigroups-and-monoids/README.md)

## Further constructions and comparisons

- [Topological group theory](topological-group-theory/README.md)
