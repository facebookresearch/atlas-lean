# Source and implementation inventory: noncommutative index foundations

This is the source note for a ten-node foundation slice of the
[functional-analysis and operator-K roadmap](https://github.com/facebookresearch/atlas-lean/issues/4301).
Its advanced KK continuation is tracked by
[the NCG/KK roadmap](https://github.com/facebookresearch/atlas-lean/issues/4300).
The articles state mathematics; this note records implementation scope.

The implementation inventory uses Atlas Main
ac6f9d76c24a9031d81fedf669b787af3c16a8af. The graph layout and annotation record were read from the published
PR14034 revision
b60a5b50e59ddad46730b6873de27bdabd138acf, based on the module/weight
graph PR14030. The graph adds ten mathematical task nodes and one folder
annotation; it adds no Lean declaration or proof-status change.

## Existing mathematics to reuse

The Calkin quotient and compact ideal already have canonical articles.
Fredholm-index homotopy and finite-rank perturbation invariance also have
articles. The compact-parametrix equivalence is the missing step required
for the full compact-perturbation route; the new page does not replace
the existing homotopy or finite-rank results.

Main already defines point-norm actions and covariant representations.
Its Haar twisted core, integrated homomorphism, L1 norm bound and
canonical regular pair are substantive source inputs. They do not yet
supply the universal crossed-product completion or its representation
correspondence, nor reduced-norm independence.

Main also has exact extension data, the Busby homomorphism type,
multiplier-unitary and outer-unitary relations, and actual closed
pullbacks. These are distinct from the reconstruction equivalence
between a given extension and the pullback of its Busby homomorphism.

The right Hilbert-module API uses the opposite coefficient algebra and
the given coefficient and carrier norms. Main's standard module and
ungraded completed interior tensor are actual constructions. The
grading of a coefficient algebra, a module, adjointable operators and
compact operators is already explicit in Main. The graded completed
tensor, countability and creation-operator requirements of the graded-tensor
page extend those inputs.

The actual cone of a C-star algebra and its evaluation map are also
present in Main. They are prerequisites for later suspension and
exact-sequence work, not new future definitions in this slice.

## Main API route

- Calkin: MathlibExt/Analysis/Normed/Operator/Compact/Calkin.lean;
  compactEndomorphismIdeal, CalkinAlgebra, CalkinAlgebra.classMap.
- Index: MathlibExt/Analysis/Normed/Operator/FredholmIndexHomotopy.lean;
  index_eq_of_continuous_path and index_add_hasFiniteRange.
- Crossed-product core:
  MathlibExt/Analysis/CStarAlgebra/CrossedProduct/HaarIntegratedForm.lean
  and CanonicalHaarRegularModel.lean; haarIntegratedHom,
  norm_haarIntegratedHom_le and canonicalRegularCovariantRepresentation.
- Extensions:
  MathlibExt/Analysis/CStarAlgebra/Extension/Basic.lean,
  BusbyDefs.lean and BusbyRelations.lean; exact pairs, BusbyHom and its
  unitary relations.
- Pullbacks: MathlibExt/Analysis/CStarAlgebra/Pullback.lean;
  NonUnitalCStarPullback.Pullback and its universal lift.
- Module norm/action:
  MathlibExt/Analysis/CStarAlgebra/Module/Right.lean,
  Standard.lean and Adjointable.lean.
- Ungraded tensor:
  MathlibExt/Analysis/CStarAlgebra/Module/InternalTensorProduct/Completion.lean;
  CompletedTensor and completedCStarModule. The interface IsModel alone
  is not evidence that a tensor object has been constructed.
- Gradings: MathlibExt/Analysis/CStarAlgebra/Grading.lean and
  Grading/Module.lean, including the operator and compact gradings.
- Algebraic graded tensor operations:
  MathlibExt/Analysis/CStarAlgebra/Grading/TensorProduct/AlgebraicOperations.lean
  and AlgebraicLaws.lean. Their Koszul laws are not a completed C-star norm.
- Cone: MathlibExt/KTheory/CStar/Cone.lean; Cone, evalZero and map.

The source files and existing article paths are bound to the pinned Atlas
revision. No current Lean declaration is given a second planned page merely
because its canonical graph linkage needs attention.

## The ten mathematical task nodes

1. Atkinson: both compact-error equations for rectangular Hilbert-space
   operators, including zero and nonseparable spaces.
2. C-star tensors: spatial/maximal norm completions, graded norm
   construction and original finite-corner compact stabilization.
3. Crossed products: full completion, reduced closure and multiplier
   representation correspondence.
4. Busby reconstruction: actual ideal action, pullback extension and
   canonical strong isomorphism fixing ideal and quotient.
5. K0: actual stable algebraic-idempotent quotient, block addition,
   group completion and nonunital relative kernel.
6. K1: all finite invertible stages, common-stage norm homotopy,
   quotient group and nonunital relative kernel.
7. Graded interior tensor: actual radical/completion, induced grading,
   countability and creation operators.
8. Stabilization: a unitary of the original countably generated module
   plus its completed standard module.
9. KK cycles: graded compact defects, literal interval base-change
   endpoints, the homotopy quotient and scalar K-homology.
10. Connections: both typed creation-operator compact errors and their
    norm-continuous path form.

Atkinson and Busby reconstruction are theorem task nodes. The other eight
carry the not_ready expansion marker, separating definitions,
quotient/descent laws and comparisons before dispatch to formalization.

## Materialized articles and stable IDs

All ten mathematical articles and the folder page have one annotation in
blueprint/links/Analysis.jsonl. They are nested at
blueprint/roadmap/Analysis/operator-algebras/gns-construction/
hilbert-cstar-modules-and-weights/noncommutative-index-foundations/.
The file names in this table are relative to that folder.

| File | Article ID | Kind | Expansion marker |
| --- | --- | --- | --- |
| atkinson-compact-parametrix.md | af_ab970bfba5750bcd08477e6f | theorem | — |
| cstar-tensor-products.md | af_10bceb97f51a6f0a5bc71a16 | def | not_ready |
| full-and-reduced-crossed-products.md | af_412f8ef89e3e1b0b29ff2087 | def | not_ready |
| busby-reconstruction.md | af_299928774b5d4f5c92737720 | theorem | — |
| stable-idempotents-and-relative-k0.md | af_9e52a6d67c0f154e1a63e2f1 | def | not_ready |
| stable-invertible-homotopy-k1.md | af_8cf6c5e44f8ed6f8856773a5 | def | not_ready |
| graded-interior-tensor-product.md | af_7c8b63c80558f722648c31c3 | def | not_ready |
| kasparov-stabilization.md | af_3562a79cccf06a681e068ea2 | theorem | not_ready |
| kasparov-homotopy-and-operator-k-homology.md | af_553d45cd4a723bf9da4d47e7 | def | not_ready |
| kasparov-connections.md | af_0303e2ad9b55fe74144d8aaa | theorem | not_ready |
| README.md | af_b2a8b253653e94159d987be8 | — | — |

The folder row has no declaration kind. The two theorem nodes without
an expansion marker remain mathematical tasks; the table does not claim that their statements or proofs are in
Lean. The eight expansion markers and all existing annotation fields are
preserved by this source update.

## Source conventions that affect scope

The textbook background covers stable idempotents, nonunital relative
K-groups, crossed products, pullbacks, countably generated modules and
Kasparov connections. The articles use broad book references.

- K0 of an arbitrary nonunital algebra is a scalar-quotient kernel.
  It is not generally the Grothendieck group of V(A).
- V(A) starts from algebraic equivalence in the actual finite-corner
  direct limit; projection and completed-stabilization replacements
  require comparison proofs.
- K1 uses all stabilized finite sizes and common-stage norm paths.
  Neither a fixed matrix size nor algebraic K1 supplies that definition.
- The universal crossed-product seminorm can include degenerate
  covariant pairs. The representation correspondence uses nondegenerate
  pairs and nondegenerate representations.
- Graded spatial tensor operators include the grading factor;
  ordinary tensor operators do not implement the Koszul signs.
- Stabilization assumes countable generation of E, not sigma-unitality
  of B. The standard module may fail to be countably generated for a
  non-sigma-unital coefficient.
- The countably generated-module convention for KK at non-sigma-unital
  B is retained, with its source distinction from an enlarged standard
  module convention.
- The inverse of a graded Kasparov cycle changes its grading,
  precomposes its representation with the coefficient grading and
  negates its operator.
- A connection requires compact graded commutation with the coefficient
  action and both creation-operator errors.
- Grassmann's literal pure-tensor formula is on the scalar external
  tensor after coefficient unitization. It is not a formula on arbitrary
  balanced D-tensors when F2 only commutes modulo compacts.

## Verified passages and scope

The exact passage evidence below uses Bruce Blackadar, *K-Theory for
Operator Algebras*, second edition, Cambridge University Press, 1998,
Mathematical Sciences Research Institute Publications 5. The roadmap
articles keep their broad book references; this inventory records the
edition, passage and any deduction used by a precise statement.

### Atkinson scope

Blackadar's paragraph 12.2.4 supplies the Calkin/Fredholm context: elements
of a stable multiplier algebra whose quotient image is invertible are
called generalized Fredholm operators. That paragraph is not the full
rectangular kernel/cokernel theorem stated by the Atlas article.

The article uses the classical compact-parametrix formulation with its
Hilbert-space scope made explicit. Its scope is supported by the exact
Atlas Riesz–Schauder kernel, closed-range, compact-adjoint and orthogonal
kernel pages linked under its proof prerequisites:

- For a Fredholm T, restrict T to the orthogonal complement of its
  finite-dimensional kernel and invert it onto its closed range. Extend
  that inverse by zero on the finite-dimensional orthogonal cokernel.
  The two parametrix errors are the negative finite-rank projections.
- Conversely, compact errors I−ST and I−TS make ker T and ker T* finite
  dimensional by the compact-eigenspace argument. On (ker T)⊥, a unit
  sequence with T x_n tending to zero would have a convergent subsequence
  because x_n=(I−ST)x_n+STx_n. Its limit would be a nonzero vector in
  both ker T and its orthogonal complement. This proves the required
  lower bound and closed range, and the orthogonal-adjoint formula gives
  the finite-dimensional cokernel.

These arguments use Hilbert orthogonal complements and compactness, not a
countable basis. The rectangular and nonseparable cases are the
article's explicit formulation justified by these kernel and compactness
arguments. The endomorphism case is the two-sided inverse equation in
the Calkin quotient.

If both spaces are finite dimensional, every operator and identity is
compact and S=0 gives both errors. This includes the two zero spaces. If
one space is zero and the other infinite dimensional, both the Fredholm
criterion and the compact-parametrix criterion fail. These cases explain
the zero-algebra quotient convention without adding a nontriviality
assumption. Higson–Roe remains a general background reference; the scope
evidence here is the verified Blackadar context and the named Atlas
prerequisites.

### Busby scope

Blackadar's Definition 15.2.1 constructs the Busby invariant from the
ideal action E→M(B). Definition 15.3.1 gives the pullback, and Example
15.3.2(a) states that any short exact extension is naturally isomorphic to
the pullback of A and M(B) along its Busby map and the multiplier quotient.
The article writes the two coordinates in the order (M(B),A); the product
coordinate permutation gives the same pullback. The fixed-endpoint strong
isomorphism convention is the first equivalence in paragraph 15.4.

The reconstruction passage imposes no essential-ideal hypothesis.
Essentiality in the preceding ideal-action discussion concerns whether
E→M(B) alone is injective. For the combined map e↦(λ_E(e),p(e)), an
element in its kernel lies in the included B and has zero multiplier
image, hence is zero. For surjectivity, lift a∈A to e∈E and correct e by
the element of B represented by m−λ_E(e). This gives the prescribed
pullback pair (m,a) without essentiality or a countability assumption.

The zero-ideal case is explicit in the article: M(0)=Q(0)=0, the pullback
is {0}×A, and the extension quotient is an isomorphism. This is a direct
case of the reconstruction equations, not an extra hypothesis on the
printed example.

### Stabilization scope

Blackadar's Theorem 13.6.2 states E⊕H_B≅H_B for a countably generated
Hilbert B-module. Its proof reduces a nonunital coefficient algebra to
its unitization and returns to the original B-modules; sigma-unitality
of B is not added. The graded statement is explicitly Theorem 14.6.1,
with E⊕Ĥ_B≅Ĥ_B as graded Hilbert B-modules. The projection realization
in the article is the restriction of this degree-zero unitary to the
E summand. Zero coefficients and modules satisfy the same equations.

## Current landing work and subsequent tasks

[PR7628](https://github.com/facebookresearch/atlas-lean/pull/7628)
contains the module, extension and asymptotic-morphism foundation work.
The presence of Busby relations or asymptotic class maps does not
complete KK cycles, connections or products.

[PR7652](https://github.com/facebookresearch/atlas-lean/pull/7652) and
[PR11958](https://github.com/facebookresearch/atlas-lean/pull/11958) are
linked prerequisite work in the task owner's current route. An exact
source/acceptance binding for their relevant APIs must precede credit;
these tracking links confer neither an imported theorem status nor a
proof-ready flag.

The next mathematical nodes after these foundations are Bott
periodicity, exponential/index boundary maps and six-term exactness,
the K0/KK scalar-coefficient comparison and index pairing, the Technical
Theorem and Kasparov product, and K-theory of integer/real crossed
products. Those are further task slices under the two tracking issues,
not prerequisites silently assumed by the present ten pages.

The existing native K0 comparison articles concern a Waldhausen/
stable-category construction. They are not operator K0 of a C-star
algebra. Likewise, the existing constructed coarse index map does not
by itself identify its cycle presentation with native operator
K-homology. Such comparisons must preserve the actual source relations.

## Graph integration record

The canonical norm-compatible right-module definition has article ID
af_50f6cddd31d633c756555af2 and belongs to PR14030. Its page is
blueprint/roadmap/Analysis/operator-algebras/gns-construction/
hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md.
The graded tensor, stabilization and Kasparov-homotopy pages link this
one definition. They do not create another module-definition article.

The K-topic folder is a further-reading child of the existing
Hilbert-module/weight topic. Its ten mathematical pages and folder
annotation keep the eleven stable IDs listed above. The compact/Fredholm
reading link to Atkinson follows that same article at its nested address.
This placement keeps the operator-algebra overview at 24 children and
adds no proof dependency through the reading link.

The graph contains the Markdown articles, their eleven annotation rows
and the explicit navigation links. The reusable implementation layer is
MathlibExt; a constructor or quotient descent uses proved prerequisites,
never a witness selected from an open assertion. No Lean declaration,
source-index output, generated task list or proof-status change is part
of this graph change.
