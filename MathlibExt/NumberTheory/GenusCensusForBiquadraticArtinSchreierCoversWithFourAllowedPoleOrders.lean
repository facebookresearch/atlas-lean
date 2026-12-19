/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# A genus census with four odd pole orders over the field of four elements
-/
namespace BiquadraticPoleCensus
open Finset
private abbrev K :=
  QuadraticAlgebra (ZMod 2) 1 1

private abbrev V :=
  Fin 256

private def plus (a b : V) : V :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 8) a.isLt b.isLt⟩

private def bit (a : V) (i : ℕ) : ZMod 2 :=
  if a.val.testBit i then 1 else 0

private def vec (a : V) (j : Fin 4) : K :=
  ⟨bit a (2 * j.val), bit a (2 * j.val + 1)⟩

private def height (a : V) : ℕ :=
  2 * (a.val.log2 / 2) + 1

private def trip (a b : V) : Finset V :=
  {a, b, plus a b}

private def good (a b : V) : Prop :=
  0 < a ∧ a < b ∧ b < plus a b

private instance instPoleGood (a b : V) : Decidable (good a b) := by
  unfold good
  infer_instance

private lemma coordAdd (a b : V) : vec (plus a b) = vec a + vec b := by
  have e (i : ℕ) : bit (plus a b) i = bit a i + bit b i := by
    unfold bit
    change (if (a.val ^^^ b.val).testBit i then _ else _) = _; rw [Nat.testBit_xor]
    cases a.val.testBit i <;> cases b.val.testBit i <;> decide
  funext j; apply QuadraticAlgebra.ext <;> exact e _

private def enc (f : Fin 4 → K) : V :=
  ⟨(∑ j : Fin 4, ((f j).re.val * 4 ^ j.val + 2 * (f j).im.val * 4 ^ j.val)) % 256, by
    omega⟩

private lemma equiv : Function.Bijective vec := by
  let instQuadPoleFintype : Fintype K :=
    Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm
  apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, ?_⟩
  · apply Function.LeftInverse.injective (g := enc)
    exact (by decide +kernel : ∀ a : V, enc (vec a) = a)
  · rw [Fintype.card_fun, Fintype.card_congr (QuadraticAlgebra.equivProd (1 : ZMod 2) 1)]
    simp [ZMod.card]

private lemma poles :
    ∀ a : V,
      a ≠ 0 →
        ∃ j : Fin 4,
          vec a j ≠ 0 ∧ height a = 2 * j.val + 1 ∧ ∀ i : Fin 4, j < i → vec a i = 0 :=
  by decide +kernel

private def P : Finset (V × V) :=
  univ.filter fun ab => good ab.1 ab.2

private def space :=
  P.image (fun ab => trip ab.1 ab.2)

private lemma abelian : ∀ a b : V, plus a b = plus b a ∧ plus a (plus a b) = b := by
  intro a b; constructor
  · apply Fin.ext; exact Nat.xor_comm ..
  · apply Fin.ext; change a.val ^^^ (a.val ^^^ b.val) = b.val
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma distinct {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    a ≠ plus a b ∧ b ≠ plus a b ∧ plus a b ≠ 0 := by
  have z (x : V) : plus x 0 = x := by apply Fin.ext; change x.val ^^^ 0 = x.val; simp
  have s : plus a a = 0 := by apply Fin.ext; dsimp [plus]; simp
  constructor
  · intro e; have v := congrArg (plus a) e; rw [s, (abelian ..).2] at v; exact hb v.symm
  constructor
  · intro e; have v := congrArg (plus b) e; rw [(abelian a b).1, (abelian ..).2] at v
    have sb : plus b b = 0 := by apply Fin.ext; dsimp [plus]; simp
    exact ha (v.symm.trans sb)
  · intro e; have v := (abelian a b).2; rw [e, z] at v; exact h v

set_option maxRecDepth 4096 in
private lemma canon {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) : trip a b ∈ space := by
  have ⟨e, f, z⟩ := distinct ha hb h; let c := plus a b
  have A : plus a c = b := (abelian ..).2
  have B : plus b c = a := by dsimp [c]; rw [(abelian a b).1, (abelian ..).2]
  have pr (u v : V) (hg : good u v) (eq : trip u v = trip a b) : trip a b ∈ space :=
    mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hg⟩, eq⟩
  have gen (u v w : V) (u0 : u ≠ 0) (uv : u < v) (vw : v < w) (e : plus u v = w)
    (s : ({ u, v, w } : Finset V) = trip a b) : trip a b ∈ space := by
    apply pr u v ⟨Fin.pos_iff_ne_zero.mpr u0, uv, e.symm ▸ vw⟩
    simpa only [trip, e] using s
  have ba := (abelian a b).1; have ca : plus c a = b := ((abelian c a).1).trans A
  have cb : plus c b = a := ((abelian c b).1).trans B
  change a ≠ c at e; change b ≠ c at f; change c ≠ 0 at z
  have sets (u v w : V) (h : ∀ x : V, x = u ∨ x = v ∨ x = w ↔ x = a ∨ x = b ∨ x = c) :
    ({ u, v, w } : Finset V) = trip a b := by
    ext x
    simpa only [trip, mem_insert, mem_singleton] using h x
  rcases lt_or_gt_of_ne h with l | l
  · rcases lt_or_gt_of_ne f with n | n
    · exact gen a b c ha l n rfl rfl
    · rcases lt_or_gt_of_ne e with m | m
      · exact gen a c b ha m n A (sets _ _ _ (by intro x; tauto))
      · exact gen c a b z m l ca (sets _ _ _ (by intro x; tauto))
  · rcases lt_or_gt_of_ne e with m | m
    · exact gen b a c hb l m ba.symm (sets _ _ _ (by intro x; tauto))
    · rcases lt_or_gt_of_ne f with n | n
      · exact gen b c a hb n m B (sets _ _ _ (by intro x; tauto))
      · exact gen c b a z n l cb (sets _ _ _ (by intro x; tauto))

set_option maxRecDepth 4096 in
private lemma inj : Set.InjOn (fun ab : V × V => trip ab.1 ab.2) P := by
  rintro ⟨a, b⟩ h ⟨x, y⟩ k eq; obtain ⟨ha, ab, bc⟩ : good a b := (mem_filter.mp h).2
  obtain ⟨hx, xy, yz⟩ : good x y := (mem_filter.mp k).2
  have mem (z : V) : z = a ∨ z = b ∨ z = plus a b ↔ z = x ∨ z = y ∨ z = plus x y := by
    simpa [trip] using (Finset.ext_iff.mp eq z)
  have m := (mem a).mp (Or.inl rfl); have n := (mem x).mpr (Or.inl rfl)
  have ax : a = x := by grind only
  subst x; have a1 := (mem b).mp (Or.inr (Or.inl rfl))
  have a2 := (mem y).mpr (Or.inr (Or.inl rfl))
  exact congrArg (fun u : V => (a, u)) (show b = y by grind only)

private def genus (S : Finset V) : ℕ :=
  (∑ a ∈ S, (height a + 1)) / 2 - 3

private lemma gen {a b : V} (h : good a b) :
    genus (trip a b) = (height a + height b + height (plus a b) + 3) / 2 - 3 := by
  obtain ⟨_, ab, bc⟩ := h; have ac := ab.trans bc; unfold genus trip
  rw [sum_insert (by simp [ab.ne, ac.ne]), sum_insert (by simp [bc.ne]), sum_singleton]
  omega

private def part (i : Fin 8 × Fin 8) : Finset (V × V) :=
  ((univ : Finset V).filter fun a => a ≠ 0 ∧ a.val.log2 = i.1.val) ×ˢ
    ((univ : Finset V).filter fun b =>
      b.val.log2 = i.2.val ∧ b.val.testBit i.1.val = false)

private def ix : Finset (Fin 8 × Fin 8) :=
  univ.filter fun i => i.1 < i.2

private def loc (i : Fin 8 × Fin 8) : ℕ :=
  i.1.val / 2 + 2 * (i.2.val / 2)

private lemma cards : ∀ i ∈ ix, (part i).card = 2 ^ i.1.val * 2 ^ (i.2.val - 1) := by
  intro i hi; rw [part, card_product]
  exact
    (by decide +kernel :
        ∀ i : Fin 8 × Fin 8,
          i ∈ ix →
            ((univ : Finset V).filter fun a => a ≠ 0 ∧ a.val.log2 = i.1.val).card *
                ((univ : Finset V).filter fun b =>
                    b.val.log2 = i.2.val ∧ b.val.testBit i.1.val = false).card =
              2 ^ i.1.val * 2 ^ (i.2.val - 1))
      i hi

private def test (a b : V) : Prop :=
  (good a b ↔ a ≠ 0 ∧ a.val.log2 < b.val.log2 ∧ b.val.testBit a.val.log2 = false) ∧
    (good a b → height (plus a b) = height b)

private instance instGenusPivotDecidable (a b : V) : Decidable (test a b) := by
  unfold test; infer_instance

private def block (n : Fin 16) : Prop :=
  ∀ u : Fin 16,
    ∀ b : V, test ⟨16 * n.val + u.val, by have h := n.isLt; have h' := u.isLt; omega⟩ b

private lemma block0 : block 0 := by unfold block; decide +kernel

private lemma block1 : block 1 := by unfold block; decide +kernel

private lemma block2 : block 2 := by unfold block; decide +kernel

private lemma block3 : block 3 := by unfold block; decide +kernel

private lemma block4 : block 4 := by unfold block; decide +kernel

private lemma block5 : block 5 := by unfold block; decide +kernel

private lemma block6 : block 6 := by unfold block; decide +kernel

private lemma block7 : block 7 := by unfold block; decide +kernel

private lemma block8 : block 8 := by unfold block; decide +kernel

private lemma block9 : block 9 := by unfold block; decide +kernel

private lemma block10 : block 10 := by unfold block; decide +kernel

private lemma block11 : block 11 := by unfold block; decide +kernel

private lemma block12 : block 12 := by unfold block; decide +kernel

private lemma block13 : block 13 := by unfold block; decide +kernel

private lemma block14 : block 14 := by unfold block; decide +kernel

private lemma block15 : block 15 := by unfold block; decide +kernel

private lemma blocks (n : Fin 16) : block n := by
  fin_cases n
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15

private lemma criterion (a b : V) : test a b := by
  let n : Fin 16 := ⟨a.val / 16, by have h := a.isLt; omega⟩
  let u : Fin 16 := ⟨a.val % 16, by omega⟩
  have eq : 16 * n.val + u.val = a.val := by dsimp [n, u]; omega
  convert blocks n u b using 1; exact Fin.ext eq.symm

set_option maxRecDepth 4096 in
private lemma union : P = ix.biUnion part := by
  ext ab; obtain ⟨a, b⟩ := ab
  rw [mem_biUnion,
    show (a, b) ∈ P ↔ good a b from mem_filter.trans (and_iff_right (mem_univ _)),
    (criterion ..).1]
  simp only [ix, part, mem_filter, mem_univ, true_and, mem_product]; constructor
  · rintro ⟨ha, h, hb⟩
    have d (x : V) : x.val.log2 < 8 := (by decide +kernel : ∀ x : V, x.val.log2 < 8) x
    exact ⟨(⟨_, d a⟩, ⟨_, d b⟩), h, ⟨ha, rfl⟩, rfl, hb⟩
  · rintro ⟨i, hi, ⟨ha, h1⟩, h2, hb⟩; rw [h1, h2]; exact ⟨ha, hi, hb⟩

private lemma disj {i j : Fin 8 × Fin 8} (h : i ≠ j) : Disjoint (part i) (part j) := by
  apply disjoint_left.mpr; intro x a b; apply h; dsimp [part] at a b
  obtain ⟨l, r⟩ := mem_product.mp a; obtain ⟨l', r'⟩ := mem_product.mp b
  exact
    Prod.ext (Fin.ext ((mem_filter.mp l).2.2.symm.trans (mem_filter.mp l').2.2))
      (Fin.ext ((mem_filter.mp r).2.1.symm.trans (mem_filter.mp r').2.1))

set_option maxRecDepth 4096 in
private lemma typeOf {i : Fin 8 × Fin 8} (hi : i ∈ ix) {a b : V} (h : (a, b) ∈ part i) :
    genus (trip a b) = loc i := by
  have hh : (a, b) ∈ P := union ▸ mem_biUnion.mpr ⟨i, hi, h⟩
  have hg : good a b := (mem_filter.mp hh).2; rw [gen hg, (criterion ..).2 hg]
  obtain ⟨l, r⟩ := mem_product.mp h; dsimp [height, loc]
  rw [(mem_filter.mp l).2.2, (mem_filter.mp r).2.1]; omega

private def expected : Fin 10 → ℕ :=
  ![1, 0, 18, 16, 72, 288, 544, 1152, 4608, 4096]

set_option maxRecDepth 4096 in
private lemma census :
    space.card = 10795 ∧
      (∀ S ∈ space, genus S < 10) ∧
        ∀ n : Fin 10, (space.filter fun S => genus S = n.val).card = expected n := by
  have count (u : Finset (Fin 8 × Fin 8)) (h : u ⊆ ix) :
    (u.biUnion part).card = ∑ i ∈ u, 2 ^ i.1.val * 2 ^ (i.2.val - 1) := by
    rw [card_biUnion (fun _ _ _ _ ne => disj ne),
      sum_congr rfl (fun i hi => cards i (h hi))]
  refine ⟨?_, ?_, ?_⟩
  · rw [space, card_image_of_injOn inj, union, count _ Subset.rfl]; decide +kernel
  · intro S h; obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h; rw [union] at hp
    obtain ⟨i, hi, hh⟩ := mem_biUnion.mp hp; rw [typeOf hi hh]
    exact (by decide +kernel : ∀ i ∈ ix, loc i < 10) i hi
  · intro n; let u := ix.filter fun i => loc i = n.val; let U := u.biUnion part
    have sub : U ⊆ P := by
      rw [union]; intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, hx⟩
    have eq :
      (space.filter fun S => genus S = n.val) = U.image (fun ab => trip ab.1 ab.2) := by
      ext S; constructor
      · intro hs; obtain ⟨h, e⟩ := mem_filter.mp hs
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h; rw [union] at hp
        obtain ⟨i, hi, hh⟩ := mem_biUnion.mp hp
        exact
          mem_image.mpr
            ⟨(a, b),
              mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, (typeOf hi hh).symm.trans e⟩, hh⟩,
              rfl⟩
      · intro hs; obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.mp hs
        obtain ⟨i, hi, hh⟩ := mem_biUnion.mp h; obtain ⟨u, v⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(a, b), sub h, rfl⟩, (typeOf u hh).trans v⟩
    rw [eq, card_image_of_injOn (inj.mono sub), show U = u.biUnion part from rfl,
      count _ (filter_subset ..)]
    exact
      (by decide +kernel :
          ∀ n : Fin 10,
            (∑ i ∈ ix.filter (fun i => loc i = n.val), 2 ^ i.1.val * 2 ^ (i.2.val - 1)) =
              expected n)
        n

private abbrev W :=
  Fin 4 → K

private noncomputable def basisEquiv : V ≃ W :=
  Equiv.ofBijective vec equiv

private def plane (S : Finset W) : Prop :=
  ∃ f g : W, f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ S = {f, g, f + g}

private def pole (f : W) : ℕ :=
  ((univ : Finset (Fin 4)).filter fun i => f i ≠ 0).sup fun i => 2 * i.val + 1

private def gon (S : Finset W) : ℕ :=
  (∑ f ∈ S, (pole f + 1)) / 2 - 3

private lemma rootHeight (a : V) (h : a ≠ 0) : pole (vec a) = height a :=
  (by decide +kernel : ∀ a : V, a ≠ 0 → pole (vec a) = height a) a h

private lemma mapTrip (a b : V) :
    (trip a b).map basisEquiv.toEmbedding = {vec a, vec b, vec a + vec b} := by
  simp only [trip, map_insert, map_singleton]; rw [← coordAdd]; rfl

set_option maxRecDepth 4096 in
private lemma transport (S : Finset V) :
    S ∈ space ↔ plane (S.map basisEquiv.toEmbedding) := by
  have z : vec 0 = 0 := by decide +kernel
  constructor
  · intro h; obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨a0, ab, _⟩ : good a b := (mem_filter.mp hp).2
    refine ⟨vec a, vec b, ?_, ?_, equiv.1.ne ab.ne, mapTrip ..⟩
    · rw [← z]; exact equiv.1.ne a0.ne'
    · rw [← z]; exact equiv.1.ne (a0.trans ab).ne'
  · rintro ⟨f, g, hf, hg, hne, he⟩; obtain ⟨a, rfl⟩ := equiv.2 f
    obtain ⟨b, rfl⟩ := equiv.2 g
    have eq : S = trip a b :=
      Finset.map_injective basisEquiv.toEmbedding (he.trans (mapTrip a b).symm)
    rw [eq]
    exact
      canon (fun e => hf (e ▸ z)) (fun e => hg (e ▸ z)) (fun e => hne (congrArg vec e))

set_option maxRecDepth 4096 in
private lemma sameGen {S : Finset V} (h : S ∈ space) :
    gon (S.map basisEquiv.toEmbedding) = genus S := by
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
  obtain ⟨za, ab, bc⟩ : good a b := (mem_filter.mp hp).2; unfold gon genus; rw [sum_map]
  congr 2; apply sum_congr rfl; intro x hx; change pole (vec x) + 1 = height x + 1
  rw [rootHeight]
  rcases (show x = a ∨ x = b ∨ x = plus a b by simpa [trip] using hx) with rfl | rfl |
    rfl
  · exact za.ne'
  · exact (za.trans ab).ne'
  · exact ((za.trans ab).trans bc).ne'

private noncomputable def bij :
    { s : Finset V // s ∈ space } ≃ { s : Finset W // plane s } :=
  Equiv.subtypeEquiv (basisEquiv.finsetCongr) (fun s => transport s)

set_option maxRecDepth 4096 in
private lemma summary :
    Nat.card { s : Finset W // plane s } = 10795 ∧
      (∀ s, plane s → gon s < 10) ∧
        ∀ n : Fin 10, Nat.card { s : Finset W // plane s ∧ gon s = n.val } = expected n := by
  rw [← Nat.card_congr bij, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨census.1, ?_, ?_⟩
  · intro s hs; obtain ⟨u, e⟩ := bij.surjective ⟨s, hs⟩
    have es := congrArg Subtype.val e; change u.val.map basisEquiv.toEmbedding = s at es
    rw [← es]; rw [sameGen u.property]; exact census.2.1 _ u.property
  · intro n
    let eq :
      ↥(space.filter fun x => genus x = n.val) ≃
        { s : Finset W // plane s ∧ gon s = n.val } :=
      Equiv.subtypeEquiv basisEquiv.finsetCongr
        (fun s => by
          change
            s ∈ _ ↔
              plane (s.map basisEquiv.toEmbedding) ∧
                gon (s.map basisEquiv.toEmbedding) = _
          rw [mem_filter, ← transport]; apply and_congr_right; intro hs; rw [sameGen hs])
    rw [← Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact census.2.2 n

/--
**A genus census of biquadratic Artin–Schreier covers over the field of four elements.**
Fix the coordinate $x$ on the projective line over $\mathbf F_4$. For
$f=a_1x+a_3x^3+a_5x^5+a_7x^7$ and $g=b_1x+b_3x^3+b_5x^5+b_7x^7$ with coefficients in
$\mathbf F_4$, adjoin solutions of $y^2+y=f$ and $z^2+z=g$. Require $f,g$ nonzero and
distinct; omit constant twists. In a fixed separable closure this gives exactly $10795$
distinct extensions. The multiplicities at genera $0,1,2,3,4,5,6,7,8,9$ are
$1,0,18,16,72,288,544,1152,4608,4096$, respectively. No other genus occurs.
Distinct extensions over the fixed base need not be distinct as abstract curves.

Use the Artin–Schreier correspondence: changes of generating equations identify exactly
the same two-dimensional subspace modulo elements $h^2+h$. All nonzero polynomials in
the chosen space have odd degree, so cannot equal $h^2+h$, even over the algebraic
closure of the constants. Infinity is the only ramified place. Use its reduced pole
order as each quadratic break, the abelian conductor–discriminant formula, and
Riemann–Hurwitz. For $S=\{f,g,f+g\}$ the genus is $\tfrac12\sum_{u\in S}(\deg u+1)-3$.
Represent the coefficient field by $\mathbf F_2[t]/(t^2+t+1)$. Ordering the three
nonzero vectors in each plane removes the six ordered choices of generators.

Source: posed as exercises in A. Obus, [Arizona Winter School 2012 problem sets](https://swc-math.github.io/aws/2012/2012ObusProblemSets.pdf#page=7),
Set 4, Problems 1–3 and 6, pp. 7–8. The exercises concern reduced cyclic equations;
the biquadratic census is derived here using the conductor–discriminant formula. -/
public theorem
  genus_census_for_biquadratic_artin_schreier_covers_with_four_allowed_pole_orders :
    let K := QuadraticAlgebra (ZMod 2) 1 1
    let W := Fin 4 → K
    let plane (S : Finset W) : Prop :=
      ∃ f g : W, f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ S = {f, g, f + g}
    let h (f : W) : ℕ :=
      ((univ : Finset (Fin 4)).filter fun i => f i ≠ 0).sup fun i => 2 * i.val + 1
    let genus (S : Finset W) : ℕ := (∑ f ∈ S, (h f + 1)) / 2 - 3
    (∀ a : K, a ≠ 0 → a ^ 3 = 1) ∧
      Nat.card { s : Finset W // plane s } = 10795 ∧
        (∀ s, plane s → genus s < 10) ∧
          ∀ n : Fin 10,
            Nat.card { s : Finset W // plane s ∧ genus s = n.val } =
              ![1, 0, 18, 16, 72, 288, 544, 1152, 4608, 4096] n := by
  intro K W plane h genus; refine ⟨?_, summary⟩; intro a ha; obtain ⟨x, y⟩ := a
  exact
    (by decide +kernel :
        ∀ x y : ZMod 2,
          (⟨x, y⟩ : QuadraticAlgebra (ZMod 2) 1 1) ≠ 0 →
            (⟨x, y⟩ : QuadraticAlgebra (ZMod 2) 1 1) ^ 3 = 1)
      x y ha


end BiquadraticPoleCensus
