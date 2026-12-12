/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SemidirectProduct
/-!
# Actions commuting with a simply transitive abelian action

Let a commutative group `C` act freely (`IsCancelSMul C S`) and transitively
(`MulAction.IsPretransitive C S`) on a set `S`, and let a group `G` act on `S` so that the two
actions commute (`SMulCommClass G C S`).

* `MulAction.range_toPermHom_le_range_toPermHom`: every permutation of `S` given by an element of
  `G` is given by an element of `C`.
* `MulAction.existsUnique_smul_eq_smul`, `MulAction.commutingHom`: on a nonempty set `S`, each
  `g ∈ G` acts on `S` as a unique `c_g ∈ C`, and `g ↦ c_g` is a group homomorphism `G →* C`. Its
  kernel is the kernel of the action (`MulAction.ker_commutingHom`), it is injective when `G` acts
  faithfully (`MulAction.commutingHom_injective`), surjective when `G` acts transitively, and an
  isomorphism when both hold (`MulAction.commutingMulEquiv`).

Then let `G` be a group of permutations of `S` each acting as an element of `C`, and `τ` an
involution of `S` with `τ (c • s) = c⁻¹ • τ s`:

* `Equiv.Perm.mul_mul_inv_eq_inv`: `τ g τ⁻¹ = g⁻¹` for `g ∈ G`;
* `Equiv.Perm.mem_sup_zpowers_iff`, `Equiv.Perm.normal_subgroupOf_sup_zpowers`,
  `Equiv.Perm.mul_sq_eq_one`: `G ⊔ ⟨τ⟩ = G ∪ Gτ`, `G` is normal in it, and every element of `Gτ`
  has order at most `2`; `G` is abelian by Mathlib's `isMulCommutative_anti` applied to
  `G ≤ (toPermHom C S).range`, whose commutativity is `Subgroup.range_isMulCommutative`;
* `Equiv.Perm.index_subgroupOf_sup_zpowers`, `Equiv.Perm.exists_mulEquiv_generalizedDihedralGroup`:
  if `τ ∉ G`, then `G` has index `2` in `G ⊔ ⟨τ⟩`, which is isomorphic to the generalized dihedral
  group `GeneralizedDihedralGroup G = G ⋊ ℤ/2ℤ`, with `τ` acting on `G` by inversion.

`MulAction.commutingHom_properties` and `Equiv.Perm.sup_zpowers_properties` state each group of
results in one theorem.

These are the two group-theoretic steps by which complex conjugation and the Galois group of the
ring class field act on the `j`-invariants of the proper ideal classes of an imaginary quadratic
order: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, §20.3, p. 7, and
B. H. Gross, *Kolyvagin's work on modular elliptic curves*, 1991, §3, p. 238.
-/

set_option autoImplicit false

@[expose] public section

namespace MulAction

variable (G C S : Type*) [Group G] [CommGroup C] [MulAction G S] [MulAction C S]
  [IsPretransitive C S] [SMulCommClass G C S]

/-- **The permutation image of an action commuting with a transitive abelian action.** Let a
commutative group `C` act transitively on a set `S` and a group `G` act on `S`, the two actions
commuting. Then every permutation of `S` given by an element of `G` is given by an element of
`C`: for each `g ∈ G` there is `c ∈ C` with `g • s = c • s` for all `s ∈ S`.

This needs neither freeness of the action of `C` nor finiteness.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, §20.3, the
paragraph before Theorem 20.14, p. 7, where the argument is made for the Galois group of the ring
class field acting on CM `j`-invariants. -/
theorem range_toPermHom_le_range_toPermHom :
    (toPermHom G S).range ≤ (toPermHom C S).range := by
  rintro _ ⟨g, rfl⟩
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    obtain ⟨c, hc⟩ := exists_smul_eq C s₀ (g • s₀)
    refine ⟨c, Equiv.ext fun s => ?_⟩
    obtain ⟨d, rfl⟩ := exists_smul_eq C s₀ s
    simp only [toPermHom_apply, toPerm_apply]
    rw [smul_comm g d s₀, ← hc, smul_smul, smul_smul, mul_comm]
  · exact ⟨1, Equiv.ext fun s => (hS ⟨s⟩).elim⟩

variable {G C S}

/-- **Each element of `G` acts as a unique element of `C`.** Let a commutative group `C` act freely
and transitively on a nonempty set `S`, and a group `G` act on `S`, the two actions commuting.
Then for each `g ∈ G` there is a unique `c ∈ C` with `g • s = c • s` for every `s ∈ S`.

The page takes `S` nonempty as part of transitivity; here it is the hypothesis `Nonempty S`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, §20.3, the
paragraph before Theorem 20.14, p. 7 ("the unique class
$[\mathfrak{a}] \in \mathrm{cl}(\mathcal{O})$ for which $E_1^\sigma = \mathfrak{a}E_1$"). -/
theorem existsUnique_smul_eq_smul [IsCancelSMul C S] [Nonempty S] (g : G) :
    ∃! c : C, ∀ s : S, g • s = c • s := by
  obtain ⟨c, hc⟩ := range_toPermHom_le_range_toPermHom G C S ⟨g, rfl⟩
  have hc' : ∀ s : S, c • s = g • s := fun s => by simpa using DFunLike.congr_fun hc s
  refine ⟨c, fun s => (hc' s).symm, fun d hd => ?_⟩
  obtain ⟨s⟩ : Nonempty S := inferInstance
  exact IsCancelSMul.right_cancel d c s (by rw [← hd s, hc'])

variable (G C S) in
/-- **The homomorphism `G → C` of an action commuting with a simply transitive abelian action.**
Let a commutative group `C` act freely and transitively on a nonempty set `S`, and a group `G`
act on `S`, the two actions commuting. Then `commutingHom G C S g` is the unique `c_g ∈ C` with
`g • s = c_g • s` for all `s ∈ S` (`existsUnique_smul_eq_smul`, `commutingHom_smul`), and
`g ↦ c_g` is a group homomorphism.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, §20.3, the
paragraph before Theorem 20.14, p. 7 ("defines a group homomorphism
$\Psi \colon \mathrm{Gal}(L/K) \to \mathrm{cl}(\mathcal{O})$"). -/
noncomputable def commutingHom [IsCancelSMul C S] [Nonempty S] : G →* C where
  toFun g := (existsUnique_smul_eq_smul (C := C) (S := S) g).choose
  map_one' := (existsUnique_smul_eq_smul (C := C) (S := S) (1 : G)).unique
    (existsUnique_smul_eq_smul (C := C) (S := S) (1 : G)).choose_spec.1 fun s => by simp
  map_mul' g h := by
    have hg := (existsUnique_smul_eq_smul (C := C) (S := S) g).choose_spec.1
    have hh := (existsUnique_smul_eq_smul (C := C) (S := S) h).choose_spec.1
    refine (existsUnique_smul_eq_smul (C := C) (S := S) (g * h)).unique
      (existsUnique_smul_eq_smul (C := C) (S := S) (g * h)).choose_spec.1 fun s => ?_
    rw [mul_smul, hh, smul_comm, hg, smul_smul, mul_comm]

/-- **`g` acts as `commutingHom G C S g`.** Under the hypotheses of `commutingHom`,
`commutingHom G C S g • s = g • s` for every `g ∈ G` and `s ∈ S`. -/
theorem commutingHom_smul [IsCancelSMul C S] [Nonempty S] (g : G) (s : S) :
    commutingHom G C S g • s = g • s :=
  ((existsUnique_smul_eq_smul (C := C) (S := S) g).choose_spec.1 s).symm

/-- `commutingHom G C S g` is the only element of `C` acting as `g`. -/
private theorem commutingHom_eq [IsCancelSMul C S] [Nonempty S] (g : G) (c : C)
    (h : ∀ s : S, g • s = c • s) : commutingHom G C S g = c :=
  (existsUnique_smul_eq_smul (C := C) (S := S) g).unique
    (existsUnique_smul_eq_smul (C := C) (S := S) g).choose_spec.1 h

/-- **The kernel of `g ↦ c_g` is the kernel of the action.** Under the hypotheses of
`commutingHom`, `g ↦ c_g` and the permutation representation `G →* Equiv.Perm S` have the same
kernel. -/
theorem ker_commutingHom [IsCancelSMul C S] [Nonempty S] :
    (commutingHom G C S).ker = (toPermHom G S).ker := by
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    ext s
    simp [← commutingHom_smul (C := C) g s, h]
  · intro h
    refine commutingHom_eq g 1 fun s => ?_
    rw [one_smul]
    simpa using DFunLike.congr_fun h s

/-- **Faithful actions give an injection `G ↪ C`.** Under the hypotheses of `commutingHom`, if `G`
acts faithfully on `S`, then `g ↦ c_g` is injective.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, §20.3, p. 7
("This homomorphism is injective because, by definition of the splitting field, the only element
of $\mathrm{Gal}(L/K)$ that acts trivially on the roots of $H_D(X)$ is the identity element"). -/
theorem commutingHom_injective [IsCancelSMul C S] [Nonempty S] [FaithfulSMul G S] :
    Function.Injective (commutingHom G C S) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hk : toPermHom G S g = 1 := by
    rw [← MonoidHom.mem_ker, ← ker_commutingHom (C := C)]
    exact hg
  exact eq_of_smul_eq_smul fun s => by
    rw [one_smul]
    simpa using DFunLike.congr_fun hk s

/-- **Transitive actions give a surjection `G → C`.** Under the hypotheses of `commutingHom`, if
`G` acts transitively on `S`, then `g ↦ c_g` is surjective.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, §20.3, p. 7,
where surjectivity of $\Psi$ is tied to the irreducibility of $H_D$ over $K$, that is, to the
transitivity of the action. -/
theorem commutingHom_surjective [IsCancelSMul C S] [Nonempty S] [IsPretransitive G S] :
    Function.Surjective (commutingHom G C S) := by
  intro c
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  obtain ⟨g, hg⟩ := exists_smul_eq G s₀ (c • s₀)
  exact ⟨g, IsCancelSMul.right_cancel _ c s₀ (by rw [commutingHom_smul, hg])⟩

variable (G C S) in
/-- **`G ≅ C` for a faithful transitive action.** Let a commutative group `C` act freely and
transitively on a nonempty set `S`, and a group `G` act faithfully and transitively on `S`, the two
actions commuting. Then `g ↦ c_g` (`commutingHom`) is an isomorphism `G ≃* C`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2025, Lecture 20, the paragraph
before Theorem 20.14 and the theorem, p. 7, which gives the injection for the Galois group of the
ring class field; the isomorphism there is the first main theorem of complex multiplication in
Lecture 21. -/
noncomputable def commutingMulEquiv [IsCancelSMul C S] [Nonempty S] [FaithfulSMul G S]
    [IsPretransitive G S] : G ≃* C :=
  MulEquiv.ofBijective (commutingHom G C S) ⟨commutingHom_injective, commutingHom_surjective⟩

/-- **`G → Equiv.Perm S` factors through `C`.** Under the hypotheses of `commutingHom`, the
permutation representation of `G` is the composite of `g ↦ c_g` with that of `C`. -/
theorem toPermHom_comp_commutingHom [IsCancelSMul C S] [Nonempty S] :
    (toPermHom C S).comp (commutingHom G C S) = toPermHom G S := by
  ext g s
  exact commutingHom_smul g s

variable (G C S) in
/-- **Permutations commuting with a simply transitive abelian action.** Let a commutative group
$C$ act simply transitively (freely and transitively) on a nonempty set $S$, and let a group $G$
act on $S$ so that the two actions commute: $g \cdot (c \cdot s) = c \cdot (g \cdot s)$ for all
$g \in G$, $c \in C$, $s \in S$. Then:

1. for each $g \in G$ there is a unique $c_g \in C$ with $g \cdot s = c_g \cdot s$ for all
   $s \in S$, and `commutingHom G C S` sends $g$ to it;
2. $g \mapsto c_g$ is a group homomorphism $G \to C$ whose kernel is the kernel of the action of
   $G$ on $S$;
3. if $G$ acts faithfully, $g \mapsto c_g$ is injective;
4. if $G$ acts faithfully and transitively, $g \mapsto c_g$ is bijective, so $G \cong C$
   (`MulAction.commutingMulEquiv`).

Nonemptiness of $S$ is a separate hypothesis here: in Mathlib every action on the empty set is
transitive.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025,
Lecture 20, §20.3, the paragraph before Theorem 20.14 and the theorem, p. 7 ("Because
$\mathrm{Ell}_{\mathcal{O}}(\mathbb{C})$ is a $\mathrm{cl}(\mathcal{O})$-torsor, the map that sends
each $\sigma \in \mathrm{Gal}(L/K)$ to the unique class
$[\mathfrak{a}] \in \mathrm{cl}(\mathcal{O})$ for which $E_1^\sigma = \mathfrak{a}E_1$ defines a
group homomorphism $\Psi \colon \mathrm{Gal}(L/K) \to \mathrm{cl}(\mathcal{O})$. This homomorphism
is injective
[...]"), where the argument is made for the Galois group of the ring class field acting on CM
$j$-invariants; the same page notes that surjectivity of $\Psi$ is equivalent to the
irreducibility of $H_D$ over $K$, that is, to transitivity. -/
theorem commutingHom_properties [IsCancelSMul C S] [Nonempty S] :
    (∀ g : G, (∃! c : C, ∀ s : S, g • s = c • s) ∧
      ∀ s : S, commutingHom G C S g • s = g • s) ∧
    (commutingHom G C S).ker = (toPermHom G S).ker ∧
    (FaithfulSMul G S → Function.Injective (commutingHom G C S)) ∧
    (FaithfulSMul G S → IsPretransitive G S → Function.Bijective (commutingHom G C S)) :=
  ⟨fun g => ⟨existsUnique_smul_eq_smul g, commutingHom_smul g⟩, ker_commutingHom,
    fun _ => commutingHom_injective,
    fun _ _ => ⟨commutingHom_injective, commutingHom_surjective⟩⟩

end MulAction

section GeneralizedDihedral

open scoped IsMulCommutative

variable (A : Type*) [Group A] [IsMulCommutative A]

/-- The action of `ℤ/2ℤ` (as `Multiplicative (ZMod 2)`) on a commutative group `A` in which the
nontrivial element acts by inversion (Mathlib's `MulEquiv.inv A`). -/
def GeneralizedDihedralGroup.invAction : Multiplicative (ZMod 2) →* MulAut A where
  toFun x := MulEquiv.inv A ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have h2 : MulEquiv.inv A ^ 2 = 1 := by
      ext a
      simp [pow_two]
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h2]

/-- **The generalized dihedral group** `Dih(A) = A ⋊ ℤ/2ℤ` of a commutative group `A`: the
semidirect product in which the nontrivial element of `ℤ/2ℤ` acts on `A` by inversion
(`GeneralizedDihedralGroup.invAction`).

Source: *Generalized dihedral group*, Wikipedia,
<https://en.wikipedia.org/wiki/Generalized_dihedral_group>, §Definition (read 2026-11-28): "For
any abelian group $H$, the generalized dihedral group of $H$, written $\mathrm{Dih}(H)$, is the
semidirect product of $H$ and $Z_2$, with $Z_2$ acting on $H$ by inverting elements." -/
abbrev GeneralizedDihedralGroup :=
  A ⋊[GeneralizedDihedralGroup.invAction A] Multiplicative (ZMod 2)

end GeneralizedDihedral

namespace Equiv.Perm

open MulAction

variable {C S : Type*} [CommGroup C] [MulAction C S] {G : Subgroup (Equiv.Perm S)}
  {τ : Equiv.Perm S}

/-- **An involution compatible with inversion inverts `G` by conjugation.** Let a commutative group
`C` act on a set `S`, let `G` be a group of permutations of `S` each of which acts as an element of
`C` (`G ≤ (toPermHom C S).range`), and let `τ` be a permutation of `S` with
`τ (c • s) = c⁻¹ • τ s`. Then `τ g τ⁻¹ = g⁻¹` for every `g ∈ G`.

This needs neither `τ² = 1` nor that `C` acts simply transitively.

Source: B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and
arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991,
235–256, §3, p. 238, as quoted on the page (complex conjugation $\tau$ "acts on
$\operatorname{Gal}(K_n/K)$ by: $\tau\sigma\tau^{-1} = \sigma^{-1}$"). -/
theorem mul_mul_inv_eq_inv (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) {g : Equiv.Perm S} (hg : g ∈ G) :
    τ * g * τ⁻¹ = g⁻¹ := by
  obtain ⟨c, rfl⟩ := hG hg
  ext s
  rw [← map_inv]
  simp only [Equiv.Perm.mul_apply, toPermHom_apply, toPerm_apply, hτ]
  exact congrArg _ (Equiv.apply_symm_apply τ s)

/-- **Elements of `Gτ` have order at most `2`.** With the hypotheses of `mul_mul_inv_eq_inv` and
`τ² = 1`, every `g τ` with `g ∈ G` satisfies `(g τ)² = 1`. -/
theorem mul_sq_eq_one (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) {g : Equiv.Perm S}
    (hg : g ∈ G) : (g * τ) ^ 2 = 1 := by
  have hinv : τ⁻¹ = τ := (eq_inv_of_mul_eq_one_left (by rw [← pow_two, hτ2])).symm
  have h := mul_mul_inv_eq_inv hG hτ hg
  rw [hinv] at h
  calc (g * τ) ^ 2 = g * (τ * g * τ) := by simp only [pow_two, mul_assoc]
    _ = 1 := by rw [h, mul_inv_cancel]

/-- The action of `ℤ/2ℤ` sending the generator to the involution `τ`. -/
private def zmodTwoHom (hτ2 : τ ^ 2 = 1) : Multiplicative (ZMod 2) →* Equiv.Perm S where
  toFun x := τ ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hτ2]

private theorem val_eq_zero_or_one (x : Multiplicative (ZMod 2)) :
    (Multiplicative.toAdd x).val = 0 ∨ (Multiplicative.toAdd x).val = 1 := by
  have := ZMod.val_lt (Multiplicative.toAdd x)
  omega

/-- The map `Dih(G) → Equiv.Perm S`, `(g, x) ↦ g τ^x`. -/
private noncomputable def dihHom [IsMulCommutative G] (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) :
    GeneralizedDihedralGroup G →* Equiv.Perm S :=
  SemidirectProduct.lift G.subtype (zmodTwoHom hτ2) fun x => by
    ext g : 1
    rcases val_eq_zero_or_one x with h | h
    · simp [GeneralizedDihedralGroup.invAction, zmodTwoHom, h]
    · have := mul_mul_inv_eq_inv hG hτ g.2
      simp [GeneralizedDihedralGroup.invAction, zmodTwoHom, h, this]

private theorem dihHom_apply [IsMulCommutative G] (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1)
    (x : GeneralizedDihedralGroup G) :
    dihHom hG hτ hτ2 x = (x.left : Equiv.Perm S) * τ ^ (Multiplicative.toAdd x.right).val := by
  rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul]
  simp [dihHom, zmodTwoHom]

private theorem range_dihHom [IsMulCommutative G] (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) :
    (dihHom hG hτ hτ2).range = G ⊔ Subgroup.zpowers τ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [dihHom_apply]
    exact Subgroup.mul_mem_sup x.left.2 (Subgroup.npow_mem_zpowers τ _)
  · refine sup_le (fun g hg => ⟨SemidirectProduct.inl ⟨g, hg⟩, ?_⟩)
      (Subgroup.zpowers_le.mpr ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), ?_⟩)
    · simp [dihHom]
    · simp [dihHom, zmodTwoHom, ZMod.val_one]

/-- **`G ⊔ ⟨τ⟩ = G ∪ Gτ`.** Let a commutative group `C` act on a set `S`, let `G` be a group of
permutations of `S` each of which acts as an element of `C`, and let `τ` be a permutation of `S`
with `τ² = 1` and `τ (c • s) = c⁻¹ • τ s`. Then the subgroup generated by `G` and `τ` consists of
the elements of `G` and of the products `g τ` with `g ∈ G`.

Source: the page's item 2, for `H = G ∪ Gτ`; *Generalized dihedral group*, Wikipedia, §Definition
(read 2026-11-28), for the structure of `Dih(H)`. -/
theorem mem_sup_zpowers_iff (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) {x : Equiv.Perm S} :
    x ∈ G ⊔ Subgroup.zpowers τ ↔ x ∈ G ∨ ∃ g ∈ G, x = g * τ := by
  have : IsMulCommutative G := isMulCommutative_anti hG
  constructor
  · intro hx
    rw [← range_dihHom hG hτ hτ2] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [dihHom_apply]
    rcases val_eq_zero_or_one y.right with h | h
    · left
      simp [h]
    · right
      exact ⟨y.left, y.left.2, by simp [h]⟩
  · rintro (hx | ⟨g, hg, rfl⟩)
    · exact Subgroup.mem_sup_left hx
    · exact Subgroup.mul_mem_sup hg (Subgroup.mem_zpowers τ)

/-- **`G` is normal in `G ⊔ ⟨τ⟩`.** With the hypotheses of `mem_sup_zpowers_iff`, `G` is a normal
subgroup of the group generated by `G` and `τ`. -/
theorem normal_subgroupOf_sup_zpowers (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) :
    (G.subgroupOf (G ⊔ Subgroup.zpowers τ)).Normal := by
  refine ⟨fun n hn h => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rcases (mem_sup_zpowers_iff hG hτ hτ2).mp h.2 with hh | ⟨g, hg, hh⟩
  · exact G.mul_mem (G.mul_mem hh hn) (G.inv_mem hh)
  · rw [hh]
    have h1 := mul_mul_inv_eq_inv hG hτ hn
    have : g * τ * (n : Equiv.Perm S) * (g * τ)⁻¹ = g * (τ * n * τ⁻¹) * g⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [this, h1]
    exact G.mul_mem (G.mul_mem hg (G.inv_mem hn)) (G.inv_mem hg)

/-- **`G` has index `2` in `G ⊔ ⟨τ⟩` when `τ ∉ G`.** With the hypotheses of `mem_sup_zpowers_iff`,
if `τ ∉ G`, then `G` has index `2` in the group generated by `G` and `τ`.

Source: *Generalized dihedral group*, Wikipedia, §Definition (read 2026-11-28): "The subgroup of
$\mathrm{Dih}(H)$ of elements $(h, 0)$ is a normal subgroup of index 2, isomorphic to $H$, while
the elements $(h, 1)$ are all their own inverse." -/
theorem index_subgroupOf_sup_zpowers (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) (hτG : τ ∉ G) :
    (G.subgroupOf (G ⊔ Subgroup.zpowers τ)).index = 2 := by
  have hinv : τ⁻¹ = τ := (eq_inv_of_mul_eq_one_left (by rw [← pow_two, hτ2])).symm
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨τ, Subgroup.mem_sup_right (Subgroup.mem_zpowers τ)⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  rcases (mem_sup_zpowers_iff hG hτ hτ2).mp b.2 with hb | ⟨g, hg, hb⟩
  · refine Or.inr ⟨hb, fun h => hτG ?_⟩
    simpa using G.mul_mem (G.inv_mem hb) h
  · refine Or.inl ⟨?_, fun h => hτG ?_⟩
    · rw [hb, mul_assoc, ← pow_two, hτ2, mul_one]
      exact hg
    · rw [hb] at h
      simpa using G.mul_mem (G.inv_mem hg) h

/-- **`G ⊔ ⟨τ⟩` is the generalized dihedral group of `G`.** Let a commutative group `C` act on a
set `S`, let `G` be a group of permutations of `S` each of which acts as an element of `C`, and
let `τ ∉ G` be a permutation of `S` with `τ² = 1` and `τ (c • s) = c⁻¹ • τ s`. Then there is an
isomorphism from `Dih(G) = G ⋊ ℤ/2ℤ`, with the generator of `ℤ/2ℤ` acting on `G` by inversion,
onto the group generated by `G` and `τ`, sending `(g, 0)` to `g` and `(1, 1)` to `τ`.

The commutativity instance on `G` is supplied by Mathlib's `isMulCommutative_anti hG`, with the
commutativity of `(toPermHom C S).range` from `Subgroup.range_isMulCommutative`. Neither finiteness
nor simple transitivity of the action of `C` is needed.

Source: *Generalized dihedral group*, Wikipedia, §Definition (read 2026-11-28), for
`Dih(G) = G ⋊ Z₂`; B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and
arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991,
235–256, §3, p. 238, for the case of complex conjugation acting on the ring class field. -/
theorem exists_mulEquiv_generalizedDihedralGroup [IsMulCommutative G]
    (hG : G ≤ (toPermHom C S).range) (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s)
    (hτ2 : τ ^ 2 = 1) (hτG : τ ∉ G) :
    ∃ e : GeneralizedDihedralGroup G ≃* ↥(G ⊔ Subgroup.zpowers τ),
      (∀ g : G, (e (SemidirectProduct.inl g) : Equiv.Perm S) = g) ∧
        (e (SemidirectProduct.inr (Multiplicative.ofAdd 1)) : Equiv.Perm S) = τ := by
  have hinj : Function.Injective (dihHom hG hτ hτ2) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [dihHom_apply] at hx
    rcases val_eq_zero_or_one x.right with h | h
    · have hl : (x.left : Equiv.Perm S) = 1 := by simpa [h] using hx
      have hr : x.right = 1 := by
        have : Multiplicative.toAdd x.right = 0 := (ZMod.val_eq_zero _).mp h
        exact this
      exact SemidirectProduct.ext (Subtype.ext hl) hr
    · exfalso
      refine hτG ?_
      have : τ = (x.left : Equiv.Perm S)⁻¹ := by
        rw [h, pow_one] at hx
        exact eq_inv_of_mul_eq_one_right hx
      rw [this]
      exact G.inv_mem x.left.2
  refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr (range_dihHom hG hτ hτ2)),
    fun g => ?_, ?_⟩
  · change dihHom hG hτ hτ2 (SemidirectProduct.inl g) = g
    simp [dihHom]
  · change dihHom hG hτ hτ2 (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = τ
    simp [dihHom, zmodTwoHom, ZMod.val_one]

/-- **An involution inverting a simply transitive abelian action gives a generalized dihedral
group.** Let a commutative group $C$ act on a set $S$, let $G$ be a group of permutations of $S$
each of which acts as an element of $C$ (`G ≤ (toPermHom C S).range`), and let $\tau$ be a
permutation of $S$ with $\tau^2 = 1$ and $\tau(c \cdot s) = c^{-1} \cdot \tau(s)$. Then:

1. $\tau g \tau^{-1} = g^{-1}$ for every $g \in G$;
2. $G$ is commutative; $H = G \cup G\tau$ is the subgroup generated by $G$ and $\tau$, and $G$ is
   normal in it; and $(g\tau)^2 = 1$ for every $g \in G$, so every element of $G\tau$ has order
   at most $2$;
3. if $\tau \notin G$, then $G$ has index $2$ in $H$, and there is an isomorphism from the
   generalized dihedral group $\mathrm{Dih}(G) = G \rtimes \mathbb{Z}/2\mathbb{Z}$ onto $H$
   sending $(g, 0)$ to $g$ and $(1, 1)$ to $\tau$.

Neither finiteness nor simple transitivity of the action of $C$ is needed; with a simply
transitive action this is the statement for any subgroup $G$ of permutations acting through $C$.

Source: B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic*
(Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256,
§3, p. 238, for complex conjugation $\tau$ acting on the ring class field
("$\tau\sigma\tau^{-1} = \sigma^{-1}$"); *Generalized dihedral group*, Wikipedia, §Definition
(read 2026-11-28), for $\mathrm{Dih}(G)$. -/
theorem sup_zpowers_properties (hG : G ≤ (toPermHom C S).range)
    (hτ : ∀ (c : C) (s : S), τ (c • s) = c⁻¹ • τ s) (hτ2 : τ ^ 2 = 1) :
    (∀ g ∈ G, τ * g * τ⁻¹ = g⁻¹) ∧
    (IsMulCommutative G ∧
      ((G ⊔ Subgroup.zpowers τ : Subgroup (Equiv.Perm S)) : Set (Equiv.Perm S)) =
        (G : Set (Equiv.Perm S)) ∪ {x | ∃ g ∈ G, x = g * τ} ∧
      (G.subgroupOf (G ⊔ Subgroup.zpowers τ)).Normal ∧
      ∀ g ∈ G, (g * τ) ^ 2 = 1) ∧
    (τ ∉ G → (G.subgroupOf (G ⊔ Subgroup.zpowers τ)).index = 2 ∧
      haveI : IsMulCommutative G := isMulCommutative_anti hG
      ∃ e : GeneralizedDihedralGroup G ≃* ↥(G ⊔ Subgroup.zpowers τ),
        (∀ g : G, (e (SemidirectProduct.inl g) : Equiv.Perm S) = g) ∧
          (e (SemidirectProduct.inr (Multiplicative.ofAdd 1)) : Equiv.Perm S) = τ) := by
  have : IsMulCommutative G := isMulCommutative_anti hG
  refine ⟨fun g hg => mul_mul_inv_eq_inv hG hτ hg, ⟨inferInstance, ?_,
    normal_subgroupOf_sup_zpowers hG hτ hτ2, fun g hg => mul_sq_eq_one hG hτ hτ2 hg⟩,
    fun hτG => ⟨index_subgroupOf_sup_zpowers hG hτ hτ2 hτG,
      exists_mulEquiv_generalizedDihedralGroup hG hτ hτ2 hτG⟩⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_union, Set.mem_ofPred_eq]
  exact mem_sup_zpowers_iff hG hτ hτ2

end Equiv.Perm
