import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderTargetClassMaps
import MathlibExtTest.CategoryTheory.Derived.RelativeTensorAcyclicZModEight
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Original coefficient quotients lost by tensoring with ZMod eight

The weak maps are the actual isomorphisms of integer modules. Identity source and target
models give the original coefficient quotient, and the native additive tensor reader gives
its further quotient. Source derived-functor existence is earned from inversion of these
weak maps through the native localization lift.

The original scalar-eight class is nonzero and its reader class is zero. The reader
projection is surjective and fails to be injective. Scalar five acts invertibly on every
reader class because every such class is killed by eight. These controls distinguish
original coefficient information from the information retained by a nonflat reader.


## Common mathematical data and notation

Let \(\mathcal M=\operatorname{ModuleCat}^{(0)}(\mathbb Z)\), \(W=\operatorname{Iso}(\mathcal
M)\), and \(L=W.Q\). Both coefficient functors and both native model functors are identities;
\(\Gamma=\Phi=\Phi^{\prime}=\mathrm{id}_W\). The identity right-derived functor exists by the
native localization lift because it inverts \(W\).

Put \(P(M)=M\otimes_{\mathbb Z}\mathbb Z/8\) and
\(G=\operatorname{Nat}(\mathrm{Id}\star\mathrm{Id},\Gamma\star\mathrm{Id})\). For an actual
replacement \(R.w:M\to R.X_1\) in \(W\), \(V(\mu)_{M,R}=\mu_M\gg R.w\) and
\(V_P(\mu)=P(V(\mu))\). Set \(N=\ker V\), \(N_P=\ker V_P\),
\(\operatorname{OriginalClasses}=G/N\) and \(\operatorname{ReaderClasses}=G/N_P\).

For integers \(k\), the original coefficient \(\mu_k\) and endomorphism \(\varepsilon_k\) have
components \(k\,\mathrm{id}_M\). \(\operatorname{scalarClass}(k)=[\mu_k]_N\),
\(\operatorname{readerScalarClass}(k)=[\mu_k]_{N_P}\), \(\pi([\mu]_N)=[\mu]_{N_P}\), and
\(\operatorname{readerScalarOperator}(k)\) is the original target quotient map induced by
\(\mu\mapsto\mu\gg\Gamma\varepsilon_k\).

Canonical quotient notation: \(q_N:G\to_{+}G/N\) is the native quotient homomorphism.

Notation: \(V,V_P,D,D_P\) are the original model, reader model, derived, and reader-derived
coefficient homomorphisms; \(S_\tau,J_\theta\) are the source and target quotient maps, and
\(\pi_P,\pi_{P,Q}\) the reader projections. \(R_\rho\) is the reader-transformation quotient
map; \(C_{R,S},e_R\) change selected families or pass to all models. \(K^s,K^t\) restrict
source/target maps to lost-class kernels, and \(E_\theta\) is the target quotient equivalence.
\(\ell_f(g)=f\gg g\), \(r_g(f)=f\gg g\), and subgroup comap is inverse image. Map comp is
ordinary function composition. Superscripts specify the actual source/target functors. These are
the named native/class maps imported or defined here. Composition is \(f\gg g=g\circ f\), and
\(F\star G=G\circ F\).

Source: the native localization-lift derived-functor instance in
`Mathlib/CategoryTheory/Functor/Derived/PointwiseRightDerived.lean:175`,
`HasRightDerivedFunctor.mk'` in `Mathlib/CategoryTheory/Functor/Derived/RightDerived.lean:189`,
the native tensor reader from
`MathlibExtTest/CategoryTheory/Derived/RelativeTensorAcyclicZModEight.lean:250`, and
`TensorProduct.lid` in `Mathlib/LinearAlgebra/TensorProduct/Associator.lean:38`. The coefficient
quotient maps are the actual maps in the general modules imported here.
-/

noncomputable section

namespace MathlibExtTest.FixedReaderClassProjectionZModEight

open CategoryTheory CategoryTheory.Functor
open RelativeTensorAcyclicZModEight
open scoped TensorProduct

/-- The original category is the native category of integer modules.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\mathcal M=\operatorname{ModuleCat}^{(0)}(\mathbb Z)
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

abbrev modules := ModuleCat.{0} ℤ

/-- The actual weak maps are module isomorphisms.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{weak}\colon \operatorname{MorphismProperty} \operatorname{modules}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

abbrev weak : MorphismProperty modules := MorphismProperty.isomorphisms modules

private lemma identity_inverts : weak.IsInvertedBy (𝟭 modules) := by
  intro X Y f hf
  letI : IsIso f := hf
  infer_instance

private lemma identity_hasRF : (𝟭 modules).HasRightDerivedFunctor weak := by
  exact Functor.HasRightDerivedFunctor.mk'
    (RF := Localization.lift (𝟭 modules) identity_inverts weak.Q)
    (α := (Localization.fac (𝟭 modules) identity_inverts weak.Q).inv)

local instance : (𝟭 modules).HasRightDerivedFunctor weak := by
  exact identity_hasRF

private lemma identity_derives : (LocalizerMorphism.id weak).Derives (𝟭 modules) := by
  intro X Y f hf
  letI : IsIso f := hf
  infer_instance

/-- Integer scalars form natural endomorphisms of the identity module functor.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{scalarEnd}(k : \mathbb{Z})\colon \mathrm{Id} \operatorname{modules}
\longrightarrow \mathrm{Id} \operatorname{modules}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

def scalarEnd (k : ℤ) : 𝟭 modules ⟶ 𝟭 modules where
  app M := k • (𝟙 M)
  naturality X Y f := by
    change f ≫ k • (𝟙 Y) = k • (𝟙 X) ≫ f
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- The original scalar coefficient has the two actual identity-composite endpoints.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{scalarCoefficient}(k : \mathbb{Z})\colon \mathrm{Id} \operatorname{modules} \star
\mathrm{Id} \operatorname{modules} \longrightarrow (\operatorname{LocalizerMorphism.id}
\operatorname{weak}) .\operatorname{functor} \star \mathrm{Id} \operatorname{modules}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

def scalarCoefficient (k : ℤ) :
    𝟭 modules ⋙ 𝟭 modules ⟶ (LocalizerMorphism.id weak).functor ⋙ 𝟭 modules where
  app M := k • (𝟙 M)
  naturality X Y f := by
    change f ≫ k • (𝟙 Y) = k • (𝟙 X) ≫ f
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- The original model coefficient quotient for the two identity model families.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{OriginalClasses}=G/N
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

abbrev OriginalClasses :=
  ((𝟭 modules ⋙ 𝟭 modules ⟶ (LocalizerMorphism.id weak).functor ⋙ 𝟭 modules) ⧸
    (fixedReaderModelValuesHom (LocalizerMorphism.id weak) (𝟭 modules) (𝟭 modules)
      (𝟭 modules) (LocalizerMorphism.id weak) (LocalizerMorphism.id weak)).ker)

/-- The coefficient quotient seen by the native tensor-with-ZMod-eight reader.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{ReaderClasses}=G/N_P
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

abbrev ReaderClasses :=
  ((𝟭 modules ⋙ 𝟭 modules ⟶ (LocalizerMorphism.id weak).functor ⋙ 𝟭 modules) ⧸
    (fixedReaderPostreaderModelValuesHom (LocalizerMorphism.id weak) (𝟭 modules)
      (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak)
      (LocalizerMorphism.id weak) tensorEight).ker)

/-- The original scalar class uses its literal coefficient representative.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{scalarClass}(k : \mathbb{Z})\colon \operatorname{OriginalClasses}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

def scalarClass (k : ℤ) : OriginalClasses := QuotientAddGroup.mk' _ (scalarCoefficient k)

/-- The scalar class seen by the tensor reader uses the same original representative.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{readerScalarClass}(k : \mathbb{Z})\colon \operatorname{ReaderClasses}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

def readerScalarClass (k : ℤ) : ReaderClasses :=
  QuotientAddGroup.mk' _ (scalarCoefficient k)

/-- The actual original-class projection uses the specified identity models and tensor reader.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{projection}\colon \operatorname{OriginalClasses} \to_{+}
\operatorname{ReaderClasses}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

def projection : OriginalClasses →+ ReaderClasses :=
  fixedReaderOriginalCoefficientClassProjection (LocalizerMorphism.id weak) weak.Q weak.Q
    (𝟭 weak.Localization)
    ((Functor.rightUnitor weak.Q) ≪≫ (Functor.leftUnitor weak.Q).symm)
    (𝟭 modules) (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak) identity_derives
    (LocalizerMorphism.id weak) identity_derives tensorEight

/-- Projection preserves the original scalar coefficient representative.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\forall (k : \mathbb{Z}),\quad \operatorname{projection} (\operatorname{scalarClass} k) =
\operatorname{readerScalarClass} k
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem projection_scalarClass (k : ℤ) : projection (scalarClass k) = readerScalarClass k := rfl

private def integerReplacement :
    (LocalizerMorphism.id weak).RightResolution integers :=
  LocalizerMorphism.RightResolution.mk (𝟙 integers) (weak.id_mem integers)

private lemma eight_tensor_element (M : modules) (z : tensorEight.obj M) :
    (8 : ℤ) • z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [← TensorProduct.tmul_smul]
    have hy : (8 : ℤ) • y = 0 := by simp [zsmul_eq_mul]
    rw [hy, TensorProduct.tmul_zero]
  | add z z' hz hz' => simp only [smul_add, hz, hz', add_zero]

private lemma eight_tensor_identity (M : modules) :
    (8 : ℤ) • (𝟙 (tensorEight.obj M)) = 0 := by
  ext z
  simpa using eight_tensor_element M z

private lemma eight_tensor_map (M : modules) :
    tensorEight.map ((scalarCoefficient 8).app M) = 0 := by
  change tensorEight.map ((8 : ℤ) • (𝟙 M)) = 0
  rw [tensorEight.map_zsmul, tensorEight.map_id]
  exact eight_tensor_identity M

private lemma scalarEight_readerKernel :
    scalarCoefficient 8 ∈
      (fixedReaderPostreaderModelValuesHom (LocalizerMorphism.id weak) (𝟭 modules)
        (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak)
        (LocalizerMorphism.id weak) tensorEight).ker := by
  change fixedReaderPostreaderModelValuesHom (LocalizerMorphism.id weak) (𝟭 modules)
    (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak)
    (LocalizerMorphism.id weak) tensorEight (scalarCoefficient 8) = 0
  funext M R
  change tensorEight.map ((scalarCoefficient 8).app M ≫ (𝟭 modules).map R.w) = 0
  rw [tensorEight.map_comp, eight_tensor_map, Limits.zero_comp]

/-- The scalar-eight reader class is zero by the actual tensor annihilation calculation.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{readerScalarClass} 8 = 0
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarClass_eight_eq_zero : readerScalarClass 8 = 0 := by
  exact (QuotientAddGroup.eq_zero_iff (scalarCoefficient 8)).2 scalarEight_readerKernel

/-- The original scalar-eight class is nonzero on the integer identity replacement.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{scalarClass} 8 ≠ 0
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem scalarClass_eight_ne_zero : scalarClass 8 ≠ 0 := by
  intro hz
  have hk := (QuotientAddGroup.eq_zero_iff (scalarCoefficient 8)).1 hz
  have hm := congrFun (congrFun hk integers) integerReplacement
  have he : (8 : ℤ) • (𝟙 integers) = 0 := by
    simpa [fixedReaderModelValuesHom, scalarCoefficient, integerReplacement] using hm
  have h1 := congrArg (fun f : integers ⟶ integers => f.hom (1 : ℤ)) he
  norm_num at h1

/-- The coefficient-class projection loses the nonzero original scalar-eight class.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{projection} (\operatorname{scalarClass} 8) = 0
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem projection_scalarEight_eq_zero : projection (scalarClass 8) = 0 := by
  rw [projection_scalarClass, readerScalarClass_eight_eq_zero]

/-- The original-class projection is surjective through actual original representatives.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{Function.Surjective} \operatorname{projection}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem projection_surjective : Function.Surjective projection :=
  fixedReaderOriginalCoefficientClassProjection_surjective (LocalizerMorphism.id weak)
    weak.Q weak.Q (𝟭 weak.Localization)
    ((Functor.rightUnitor weak.Q) ≪≫ (Functor.leftUnitor weak.Q).symm)
    (𝟭 modules) (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak) identity_derives
    (LocalizerMorphism.id weak) identity_derives tensorEight

/-- Tensoring with the zero-divisor coefficient ring gives a surjective coefficient-class projection
that fails to be injective.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\neg \operatorname{Function.Injective} \operatorname{projection}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem projection_not_injective : ¬ Function.Injective projection := by
  intro hi
  have hz := hi (projection_scalarEight_eq_zero.trans projection.map_zero.symm)
  exact scalarClass_eight_ne_zero hz

private lemma eight_tensor_hom {M N : modules}
    (f : tensorEight.obj M ⟶ tensorEight.obj N) : (8 : ℤ) • f = 0 := by
  ext z
  simpa using eight_tensor_element N (f.hom z)

/-- Every original coefficient class seen by the tensor reader is killed by eight.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\forall (x : \operatorname{ReaderClasses}),\quad (8 : \mathbb{Z}) \cdot x = 0
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem eight_zsmul_readerClass (x : ReaderClasses) : (8 : ℤ) • x = 0 := by
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  change QuotientAddGroup.mk' _ ((8 : ℤ) • μ) = 0
  apply (QuotientAddGroup.eq_zero_iff ((8 : ℤ) • μ)).2
  change fixedReaderPostreaderModelValuesHom (LocalizerMorphism.id weak) (𝟭 modules)
    (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak)
    (LocalizerMorphism.id weak) tensorEight ((8 : ℤ) • μ) = 0
  funext M R
  change tensorEight.map (((8 : ℤ) • μ).app M ≫ (𝟭 modules).map R.w) = 0
  rw [NatTrans.app_zsmul, Preadditive.zsmul_comp, tensorEight.map_zsmul]
  exact eight_tensor_hom _

/-- The scalar operator is the actual general target map on the reader quotient.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{readerScalarOperator}(k : \mathbb{Z})\colon \operatorname{ReaderClasses} \to_{+}
\operatorname{ReaderClasses}
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

def readerScalarOperator (k : ℤ) : ReaderClasses →+ ReaderClasses :=
  fixedReaderPostreaderTargetCoefficientClassMap (LocalizerMorphism.id weak) weak.Q weak.Q
    (𝟭 weak.Localization)
    ((Functor.rightUnitor weak.Q) ≪≫ (Functor.leftUnitor weak.Q).symm)
    (𝟭 modules) (𝟭 modules) (𝟭 modules) (𝟭 modules) (LocalizerMorphism.id weak)
    identity_derives (LocalizerMorphism.id weak) identity_derives identity_derives tensorEight
    (scalarEnd k)

/-- The target scalar transformation acts by the same scalar on every reader class.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\forall (k : \mathbb{Z}) (x : \operatorname{ReaderClasses}),\quad
\operatorname{readerScalarOperator} k x = k \cdot x
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarOperator_apply (k : ℤ) (x : ReaderClasses) :
    readerScalarOperator k x = k • x := by
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  change QuotientAddGroup.mk' _ (μ ≫ whiskerLeft (LocalizerMorphism.id weak).functor
    (scalarEnd k)) = QuotientAddGroup.mk' _ (k • μ)
  congr 1
  apply NatTrans.ext
  funext M
  rw [NatTrans.comp_app, NatTrans.app_zsmul]
  change μ.app M ≫ k • (𝟙 M) = k • μ.app M
  rw [Preadditive.comp_zsmul, Category.comp_id]

private lemma scalarCoefficient_zsmul (k n : ℤ) :
    k • scalarCoefficient n = scalarCoefficient (k * n) := by
  apply NatTrans.ext
  funext M
  rw [NatTrans.app_zsmul]
  change k • (n • (𝟙 M)) = (k * n) • (𝟙 M)
  exact smul_smul k n (𝟙 M)

/-- Integer scalar multiplication of an original reader scalar class is the class of the original
product scalar.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\forall (k n : \mathbb{Z}),\quad k \cdot \operatorname{readerScalarClass} n =
\operatorname{readerScalarClass} (k * n)
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarClass_zsmul (k n : ℤ) :
    k • readerScalarClass n = readerScalarClass (k * n) := by
  unfold readerScalarClass
  rw [← map_zsmul, scalarCoefficient_zsmul]

/-- The scalar-four reader class remains nonzero, as detected on the integer identity replacement by
the original tensor unit probe.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{readerScalarClass} 4 ≠ 0
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarClass_four_ne_zero : readerScalarClass 4 ≠ 0 := by
  intro hz
  have hk := (QuotientAddGroup.eq_zero_iff (scalarCoefficient 4)).1 hz
  have hm := congrFun (congrFun hk integers) integerReplacement
  have he : tensorEight.map ((4 : ℤ) • (𝟙 integers)) = 0 := by
    simpa [fixedReaderPostreaderModelValuesHom, scalarCoefficient, integerReplacement] using hm
  rw [tensorEight.map_zsmul, tensorEight.map_id] at he
  have hp := congrArg (fun f : tensorEight.obj integers ⟶ tensorEight.obj integers =>
    TensorProduct.lid ℤ (ZMod 8) (f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8)))) he
  norm_num [TensorProduct.lid_tmul, zsmul_eq_mul] at hp

/-- The actual scalar-two target coefficient map kills the nonzero scalar-four reader class. This is
a zero-divisor obstruction within the retained quotient itself.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{readerScalarOperator} 2 (\operatorname{readerScalarClass} 4) = 0
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarOperator_two_kills_four :
    readerScalarOperator 2 (readerScalarClass 4) = 0 := by
  rw [readerScalarOperator_apply, readerScalarClass_zsmul]
  change readerScalarClass 8 = 0
  exact readerScalarClass_eight_eq_zero

/-- Scalar two is not injective on the actual reader coefficient quotient.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\neg \operatorname{Function.Injective} (\operatorname{readerScalarOperator} 2)
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarOperator_two_not_injective :
    ¬ Function.Injective (readerScalarOperator 2) := by
  intro hi
  have he := hi (readerScalarOperator_two_kills_four.trans (readerScalarOperator 2).map_zero.symm)
  exact readerScalarClass_four_ne_zero he

/-- Scalar five is its own inverse on the reader quotient because twenty-five minus one is three
times eight.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\forall (x : \operatorname{ReaderClasses}),\quad \operatorname{readerScalarOperator} 5
(\operatorname{readerScalarOperator} 5 x) = x
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarOperator_five_square (x : ReaderClasses) :
    readerScalarOperator 5 (readerScalarOperator 5 x) = x := by
  rw [readerScalarOperator_apply, readerScalarOperator_apply, smul_smul]
  have h24 : (24 : ℤ) • x = 0 := by
    calc
      (24 : ℤ) • x = (3 : ℤ) • ((8 : ℤ) • x) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [eight_zsmul_readerClass, smul_zero]
  calc
    ((5 : ℤ) * 5) • x = ((24 : ℤ) + 1) • x := by norm_num
    _ = (24 : ℤ) • x + x := by rw [add_smul, one_smul]
    _ = x := by rw [h24, zero_add]

/-- The scalar-five target coefficient map is bijective on the reader quotient.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{Function.Bijective} (\operatorname{readerScalarOperator} 5)
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem readerScalarOperator_five_bijective : Function.Bijective (readerScalarOperator 5) := by
  constructor
  · intro x y hxy
    have h5 := congrArg (readerScalarOperator 5) hxy
    simpa [readerScalarOperator_five_square] using h5
  · intro x
    exact ⟨readerScalarOperator 5 x, readerScalarOperator_five_square x⟩

/-- The genuine nonflat control combines original information loss with an invertible coefficient
operator on the retained quotient.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{Function.Surjective} \operatorname{projection} \land \neg
\operatorname{Function.Injective} \operatorname{projection} \land \operatorname{scalarClass} 8 ≠
0 \land \operatorname{projection} (\operatorname{scalarClass} 8) = 0 \land
\operatorname{Function.Bijective} (\operatorname{readerScalarOperator} 5)
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem nonflat_projection_and_positive_unit_control :
    Function.Surjective projection ∧ ¬ Function.Injective projection ∧
      scalarClass 8 ≠ 0 ∧ projection (scalarClass 8) = 0 ∧
        Function.Bijective (readerScalarOperator 5) :=
  ⟨projection_surjective, projection_not_injective, scalarClass_eight_ne_zero,
    projection_scalarEight_eq_zero, readerScalarOperator_five_bijective⟩

/-- The same original reader quotient has a noninjective scalar-two operator and a bijective
scalar-five operator, with the explicit nonzero scalar-four kernel class.

Use the module’s integer/isomorphism-model/tensor data; local scalars and classes have the
displayed types.

$$
\operatorname{readerScalarClass} 4 ≠ 0 \land \operatorname{readerScalarOperator} 2
(\operatorname{readerScalarClass} 4) = 0 \land \neg \operatorname{Function.Injective}
(\operatorname{readerScalarOperator} 2) \land \operatorname{Function.Bijective}
(\operatorname{readerScalarOperator} 5)
$$

Source: the native localization lift, tensor unit probe, and original quotient maps.
-/

theorem zero_divisor_and_unit_reader_contrast :
    readerScalarClass 4 ≠ 0 ∧ readerScalarOperator 2 (readerScalarClass 4) = 0 ∧
      ¬ Function.Injective (readerScalarOperator 2) ∧
        Function.Bijective (readerScalarOperator 5) :=
  ⟨readerScalarClass_four_ne_zero, readerScalarOperator_two_kills_four,
    readerScalarOperator_two_not_injective, readerScalarOperator_five_bijective⟩

end MathlibExtTest.FixedReaderClassProjectionZModEight
