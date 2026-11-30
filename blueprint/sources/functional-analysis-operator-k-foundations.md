# Source and implementation inventory: noncommutative index foundations

This is the source note for a ten-node foundation slice of the
[functional-analysis and operator-K roadmap](https://github.com/facebookresearch/atlas-lean/issues/4301).
Its advanced KK continuation is tracked by
[the NCG/KK roadmap](https://github.com/facebookresearch/atlas-lean/issues/4300).
The articles state mathematics; this note records implementation scope.

The inspected Atlas baseline is Main
ac6f9d76c24a9031d81fedf669b787af3c16a8af. Existence of a source declaration
or an article at that baseline is not a new assertion that its proof,
compiled prerequisites or current graph status have been verified here.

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
tensor, countability and creation-operator requirements of the proposed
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

## The ten proposed gaps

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

Atkinson and Busby reconstruction are precise theorem proposals. The
other eight retain not_ready expansion proposals: their replacement
leaves must separate definitions, quotient/descent laws and comparisons.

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

## Current landing work and subsequent tasks

[PR7628](https://github.com/facebookresearch/atlas-lean/pull/7628)
contains the module, extension and asymptotic-morphism foundation work.
The presence of Busby relations or asymptotic class maps does not
complete KK cycles, connections or products.

[PR7652](https://github.com/facebookresearch/atlas-lean/pull/7652) and
[PR11958](https://github.com/facebookresearch/atlas-lean/pull/11958) are
linked prerequisite work in the task owner's current route. An exact
source/acceptance binding for their relevant APIs must precede credit;
this proposal gives neither an imported theorem status nor a proof-ready
flag to those links.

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

## Integration boundary

The norm-compatible right-module definition belongs to the preceding
operator-algebra graph proposal. This slice links that one proposed
page and must be based on its accepted parent or a combined reviewed
tree. It does not duplicate the other proposal's page or claim that
it already exists on Main.

The proposed source layer for reusable prerequisites is MathlibExt.
A constructor or quotient descent uses proved prerequisites, never a
witness selected from an open assertion.

This preparation writes Markdown and an inventory only. It creates no
article IDs, annotations, status flags, source-index output, Lean
declarations, Git commits or public changes. Canonical graph/task
validation belongs to the later materialized graph tree.
